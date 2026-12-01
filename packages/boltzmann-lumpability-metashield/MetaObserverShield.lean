-- SPDX-License-Identifier: MIT
/-
Abstract algebraic specification model of an axiom-profile classifier, a
`ctorIdx._impl` declaration filter, and a decidable non-vacuity guard.

Scope. Everything in this module operates on caller-supplied data: axiom names
(as strings or `AxiomId` values), declaration metadata (`DeclMeta`) and
propositional statement skeletons (`PropExpr` / `FormalStmt`). The module does
not inspect a real Lean environment or `.olean` files; the guarantees proved here
(soundness, monotonicity, fail-closed rejection) hold relative to that input.

Pure `Init` Lean 4.36.0: axioms `[propext, Quot.sound]` only, no Mathlib, no
`Classical.choice`.
-/

namespace MetaObserverShield

-- ============================================================
-- Part 1: Axiom Identifiers & Constructive Tier Lattice
-- ============================================================

/-- Axiom identifiers tracked by the classifier. Each constructor stands for one external
`#print axioms` name; the exact external strings appear only in `parseAxiomName`. -/
inductive AxiomId where
  | axPropext
  | axQuotSound
  | axClassicalChoice
  | axSorrySentinel
  | axReduceBool
  | axTrustCompiler
  | custom (name : String)
  deriving DecidableEq, Repr

/-- Exact string parser matching `#print axioms` output; unknown names fail closed to `.custom`. -/
def parseAxiomName (s : String) : AxiomId :=
  if s = "propext" then .axPropext
  else if s = "Quot.sound" then .axQuotSound
  else if s = "Classical.choice" then .axClassicalChoice
  else if s = "sorryAx" then .axSorrySentinel
  else if s = "Lean.ofReduceBool" then .axReduceBool
  else if s = "Lean.trustCompiler" then .axTrustCompiler
  else .custom s

/-- Constructive certification tier ordered by severity (`Tier0 < Tier1 < Rejected`). -/
inductive AxiomTier where
  | Tier0_PureInit
  | Tier1_Classical
  | Rejected_Unsound
  deriving DecidableEq, Repr

/-- Numeric severity rank for the 3-level certification lattice. -/
def tierRank : AxiomTier → Nat
  | .Tier0_PureInit => 0
  | .Tier1_Classical => 1
  | .Rejected_Unsound => 2

/-- Severity partial order (`t1 ≤ t2` means `t2` is at least as restrictive / less constructive). -/
def tierLe (t1 t2 : AxiomTier) : Prop := tierRank t1 ≤ tierRank t2

instance (t1 t2 : AxiomTier) : Decidable (tierLe t1 t2) :=
  inferInstanceAs (Decidable (tierRank t1 ≤ tierRank t2))

/-- Lattice join (worst / least constructive of two tiers). -/
def tierJoin (t1 t2 : AxiomTier) : AxiomTier :=
  if tierRank t1 ≤ tierRank t2 then t2 else t1

theorem tierLe_refl (t : AxiomTier) : tierLe t t := Nat.le_refl _

theorem tierLe_trans {t1 t2 t3 : AxiomTier} (h1 : tierLe t1 t2) (h2 : tierLe t2 t3) :
    tierLe t1 t3 := Nat.le_trans h1 h2

theorem tierLe_antisymm {t1 t2 : AxiomTier} (h1 : tierLe t1 t2) (h2 : tierLe t2 t1) :
    t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [tierLe, tierRank] at h1 h2 ⊢

theorem tierJoin_comm (t1 t2 : AxiomTier) : tierJoin t1 t2 = tierJoin t2 t1 := by
  cases t1 <;> cases t2 <;> rfl

theorem tierJoin_assoc (t1 t2 t3 : AxiomTier) :
    tierJoin (tierJoin t1 t2) t3 = tierJoin t1 (tierJoin t2 t3) := by
  cases t1 <;> cases t2 <;> cases t3 <;> rfl

theorem tierJoin_idem (t : AxiomTier) : tierJoin t t = t := by
  cases t <;> rfl

theorem tierJoin_tier0_left (t : AxiomTier) : tierJoin .Tier0_PureInit t = t := by
  cases t <;> rfl

theorem tierJoin_rejected_left (t : AxiomTier) :
    tierJoin .Rejected_Unsound t = .Rejected_Unsound := by
  cases t <;> rfl

theorem tierLe_join_left (t1 t2 : AxiomTier) : tierLe t1 (tierJoin t1 t2) := by
  cases t1 <;> cases t2 <;> decide

theorem tierLe_join_right (t1 t2 : AxiomTier) : tierLe t2 (tierJoin t1 t2) := by
  cases t1 <;> cases t2 <;> decide

theorem tierJoin_le_iff (t1 t2 u : AxiomTier) :
    tierLe (tierJoin t1 t2) u ↔ tierLe t1 u ∧ tierLe t2 u := by
  cases t1 <;> cases t2 <;> cases u <;> decide

theorem tierJoin_mono {a1 a2 b1 b2 : AxiomTier} (ha : tierLe a1 a2) (hb : tierLe b1 b2) :
    tierLe (tierJoin a1 b1) (tierJoin a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [tierLe, tierRank, tierJoin] at ha hb ⊢

-- ============================================================
-- Part 2: Modeled `ctorIdx._impl` Declaration Filter
-- ============================================================

/-
Lean 4.36.0 adds the auxiliary constants `<Ind>.ctorIdx` and `<Ind>.ctorIdx._impl`
to the environment when an enumeration inductive `<Ind>` is declared (observed by
listing the environment after declaring a three-constructor inductive; that probe is
a meta-program and is not part of this bundle). The filter below is a model of an
allowlist for that naming pattern: it decides acceptance from the `DeclMeta` record
supplied by the caller and does not itself read compiler metadata.
-/

/-- Implementation-escape classification for a declaration record. -/
inductive ImplKind where
  | none
  | compilerCtorIdx (inductiveName : String)
  | userImplementedBy (target : String)
  | externStub (symbol : String)
  deriving DecidableEq, Repr

/-- Caller-supplied metadata of a declaration audited for kernel escapes.
Fail-closed guarantees are relative to the correctness of these fields. -/
structure DeclMeta where
  name : String
  isCompilerGenerated : Bool
  isUnsafe : Bool
  implKind : ImplKind
  deriving DecidableEq, Repr

/--
Fail-closed `ctorIdx._impl` allowlist: accepts only records that are marked
compiler-generated and not unsafe, have `implKind = .compilerCtorIdx <Ind>` with a nonempty
`<Ind>`, and are named exactly `<Ind>.ctorIdx._impl`.
-/
def isAllowedCtorIdxImpl (d : DeclMeta) : Bool :=
  match d.implKind with
  | .compilerCtorIdx ind =>
    d.isCompilerGenerated && !d.isUnsafe && decide (ind ≠ "") && decide (d.name = ind ++ ".ctorIdx._impl")
  | _ => false

/-- A declaration record is accepted iff it is not marked unsafe and uses either no
implementation escape or the allowlisted `ctorIdx._impl` pattern. -/
def isDeclSafe (d : DeclMeta) : Bool :=
  !d.isUnsafe && (decide (d.implKind = .none) || isAllowedCtorIdxImpl d)

/-- A record of the form `<Ind>.ctorIdx._impl` marked compiler-generated passes the filter. -/
theorem ctorIdxImpl_accepted (ind : String) (hne : ind ≠ "") :
    isDeclSafe ⟨ind ++ ".ctorIdx._impl", true, false, .compilerCtorIdx ind⟩ = true := by
  unfold isDeclSafe isAllowedCtorIdxImpl
  simp [hne]

/-- Any record with `implKind = .userImplementedBy _` is rejected, whatever its name or
`isCompilerGenerated` flag. -/
theorem user_implementedBy_rejected (name target : String) (gen uns : Bool) :
    isDeclSafe ⟨name, gen, uns, .userImplementedBy target⟩ = false := by
  cases uns <;> simp [isDeclSafe, isAllowedCtorIdxImpl]

/-- Any record marked unsafe is rejected, even if its `implKind` is `.compilerCtorIdx`. -/
theorem unsafe_decl_rejected (name : String) (gen : Bool) (k : ImplKind) :
    isDeclSafe ⟨name, gen, true, k⟩ = false := by
  simp [isDeclSafe]

/-- Any record with `implKind = .externStub _` is rejected. -/
theorem extern_stub_rejected (name sym : String) (gen uns : Bool) :
    isDeclSafe ⟨name, gen, uns, .externStub sym⟩ = false := by
  cases uns <;> simp [isDeclSafe, isAllowedCtorIdxImpl]

/-- Any record claiming `.compilerCtorIdx` without the compiler-generated flag is rejected. -/
theorem forged_ctorIdx_rejected (name ind : String) (uns : Bool) :
    isDeclSafe ⟨name, false, uns, .compilerCtorIdx ind⟩ = false := by
  cases uns <;> simp [isDeclSafe, isAllowedCtorIdxImpl]

-- ============================================================
-- Part 3: Constructive Axiom-Profile Classifier (Soundness & Monotonicity)
-- ============================================================

/-- Single-axiom tier classification. -/
def classifyAxiom : AxiomId → AxiomTier
  | .axPropext => .Tier0_PureInit
  | .axQuotSound => .Tier0_PureInit
  | .axClassicalChoice => .Tier1_Classical
  | .axSorrySentinel => .Rejected_Unsound
  | .axReduceBool => .Rejected_Unsound
  | .axTrustCompiler => .Rejected_Unsound
  | .custom _ => .Rejected_Unsound

/-- Decidable classifier over an axiom set (as reported by `#print axioms`). -/
def classifyProfile : List AxiomId → AxiomTier
  | [] => .Tier0_PureInit
  | a :: rest => tierJoin (classifyAxiom a) (classifyProfile rest)

/-- Combined classifier over an axiom list and a list of declaration records. -/
def classifyAudit (axs : List AxiomId) (decls : List DeclMeta) : AxiomTier :=
  if decls.all isDeclSafe then classifyProfile axs else .Rejected_Unsound

/-- Exact string-list wrapper over raw `#print axioms` output. -/
def classifyAxiomStrings (names : List String) : AxiomTier :=
  classifyProfile (names.map parseAxiomName)

/-- Unknown axiom strings never silently classify as constructive or classical. -/
theorem parseAxiomName_unknown_rejected (s : String)
    (h1 : s ≠ "propext") (h2 : s ≠ "Quot.sound") (h3 : s ≠ "Classical.choice") :
    classifyAxiom (parseAxiomName s) = .Rejected_Unsound := by
  unfold parseAxiomName
  simp only [h1, h2, h3, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- Exact soundness & completeness characterization of `Tier0_PureInit`:
a profile is `Tier0_PureInit` iff EVERY axiom in it is `propext` or `Quot.sound`. -/
theorem classifyProfile_tier0_iff (axs : List AxiomId) :
    classifyProfile axs = .Tier0_PureInit ↔
    ∀ a ∈ axs, a = .axPropext ∨ a = .axQuotSound := by
  induction axs with
  | nil =>
    constructor
    · intro _ a ha; cases ha
    · intro _; rfl
  | cons x rest ih =>
    simp only [classifyProfile]
    constructor
    · intro h a ha
      have hle : tierLe (tierJoin (classifyAxiom x) (classifyProfile rest)) .Tier0_PureInit := by
        rw [h]; exact tierLe_refl _
      have ⟨hx, hr⟩ := (tierJoin_le_iff _ _ _).mp hle
      have hx0 : classifyAxiom x = .Tier0_PureInit :=
        tierLe_antisymm hx (by cases classifyAxiom x <;> decide)
      have hr0 : classifyProfile rest = .Tier0_PureInit :=
        tierLe_antisymm hr (by cases classifyProfile rest <;> decide)
      cases ha with
      | head =>
        cases x <;> simp [classifyAxiom] at hx0
        · exact Or.inl rfl
        · exact Or.inr rfl
      | tail _ hmem => exact ih.mp hr0 a hmem
    · intro hall
      have hx : classifyAxiom x = .Tier0_PureInit := by
        cases hall x (List.Mem.head rest) with
        | inl h => rw [h]; rfl
        | inr h => rw [h]; rfl
      have hr : classifyProfile rest = .Tier0_PureInit :=
        ih.mpr (fun a ha => hall a (List.Mem.tail x ha))
      rw [hx, hr]; rfl

/-- Exact soundness characterization of non-rejection:
a profile avoids `Rejected_Unsound` iff every axiom lies in
`{propext, Quot.sound, Classical.choice}`. -/
theorem classifyProfile_not_rejected_iff (axs : List AxiomId) :
    classifyProfile axs ≠ .Rejected_Unsound ↔
    ∀ a ∈ axs, a = .axPropext ∨ a = .axQuotSound ∨ a = .axClassicalChoice := by
  induction axs with
  | nil =>
    constructor
    · intro _ a ha; cases ha
    · intro _; decide
  | cons x rest ih =>
    simp only [classifyProfile]
    constructor
    · intro h a ha
      have hne_x : classifyAxiom x ≠ .Rejected_Unsound := by
        intro hx; rw [hx, tierJoin_rejected_left] at h; exact h rfl
      have hne_r : classifyProfile rest ≠ .Rejected_Unsound := by
        intro hr; rw [hr, tierJoin_comm, tierJoin_rejected_left] at h; exact h rfl
      cases ha with
      | head =>
        cases x <;> simp [classifyAxiom] at hne_x
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | tail _ hmem => exact ih.mp hne_r a hmem
    · intro hall
      have hne_x : classifyAxiom x ≠ .Rejected_Unsound := by
        rcases hall x (List.Mem.head rest) with h | h | h <;> rw [h] <;> decide
      have hne_r : classifyProfile rest ≠ .Rejected_Unsound :=
        ih.mpr (fun a ha => hall a (List.Mem.tail x ha))
      cases hx : classifyAxiom x <;> cases hr : classifyProfile rest <;>
        simp [hx, hr, tierJoin, tierRank] at hne_x hne_r ⊢

/-- The `sorryAx` sentinel (`.axSorrySentinel`) forces `Rejected_Unsound`. -/
theorem classifyProfile_rejected_of_sorry {axs : List AxiomId} (h : .axSorrySentinel ∈ axs) :
    classifyProfile axs = .Rejected_Unsound := by
  cases hc : classifyProfile axs with
  | Rejected_Unsound => rfl
  | Tier0_PureInit =>
    have hne : classifyProfile axs ≠ .Rejected_Unsound := by rw [hc]; decide
    rcases (classifyProfile_not_rejected_iff axs).mp hne .axSorrySentinel h with h1 | h1 | h1 <;> cases h1
  | Tier1_Classical =>
    have hne : classifyProfile axs ≠ .Rejected_Unsound := by rw [hc]; decide
    rcases (classifyProfile_not_rejected_iff axs).mp hne .axSorrySentinel h with h1 | h1 | h1 <;> cases h1

/-- The `Lean.ofReduceBool` identifier (`.axReduceBool`) forces `Rejected_Unsound`. -/
theorem classifyProfile_rejected_of_reduceBool {axs : List AxiomId} (h : .axReduceBool ∈ axs) :
    classifyProfile axs = .Rejected_Unsound := by
  cases hc : classifyProfile axs with
  | Rejected_Unsound => rfl
  | Tier0_PureInit =>
    have hne : classifyProfile axs ≠ .Rejected_Unsound := by rw [hc]; decide
    rcases (classifyProfile_not_rejected_iff axs).mp hne .axReduceBool h with h1 | h1 | h1 <;> cases h1
  | Tier1_Classical =>
    have hne : classifyProfile axs ≠ .Rejected_Unsound := by rw [hc]; decide
    rcases (classifyProfile_not_rejected_iff axs).mp hne .axReduceBool h with h1 | h1 | h1 <;> cases h1

/-- The `Lean.trustCompiler` identifier (`.axTrustCompiler`) forces `Rejected_Unsound`. -/
theorem classifyProfile_rejected_of_compilerTrust {axs : List AxiomId} (h : .axTrustCompiler ∈ axs) :
    classifyProfile axs = .Rejected_Unsound := by
  cases hc : classifyProfile axs with
  | Rejected_Unsound => rfl
  | Tier0_PureInit =>
    have hne : classifyProfile axs ≠ .Rejected_Unsound := by rw [hc]; decide
    rcases (classifyProfile_not_rejected_iff axs).mp hne .axTrustCompiler h with h1 | h1 | h1 <;> cases h1
  | Tier1_Classical =>
    have hne : classifyProfile axs ≠ .Rejected_Unsound := by rw [hc]; decide
    rcases (classifyProfile_not_rejected_iff axs).mp hne .axTrustCompiler h with h1 | h1 | h1 <;> cases h1

/-- Exact string-level classification of the standard `#print axioms` names. -/
theorem classifyAxiomStrings_standard :
    classifyAxiomStrings ["propext", "Quot.sound"] = .Tier0_PureInit ∧
    classifyAxiomStrings ["propext", "Classical.choice", "Quot.sound"] = .Tier1_Classical ∧
    classifyAxiomStrings ["sorryAx"] = .Rejected_Unsound ∧
    classifyAxiomStrings ["Lean.ofReduceBool"] = .Rejected_Unsound ∧
    classifyAxiomStrings ["Lean.trustCompiler"] = .Rejected_Unsound ∧
    classifyAxiomStrings ["myAxiom"] = .Rejected_Unsound := by
  decide

/-- Any custom axiom forces immediate `Rejected_Unsound`. -/
theorem classifyProfile_rejected_of_custom {axs : List AxiomId} {s : String} (h : .custom s ∈ axs) :
    classifyProfile axs = .Rejected_Unsound := by
  cases hc : classifyProfile axs with
  | Rejected_Unsound => rfl
  | Tier0_PureInit =>
    have hne : classifyProfile axs ≠ .Rejected_Unsound := by rw [hc]; decide
    rcases (classifyProfile_not_rejected_iff axs).mp hne (.custom s) h with h1 | h1 | h1 <;> cases h1
  | Tier1_Classical =>
    have hne : classifyProfile axs ≠ .Rejected_Unsound := by rw [hc]; decide
    rcases (classifyProfile_not_rejected_iff axs).mp hne (.custom s) h with h1 | h1 | h1 <;> cases h1

theorem classifyAxiom_le_profile {a : AxiomId} {axs : List AxiomId} (h : a ∈ axs) :
    tierLe (classifyAxiom a) (classifyProfile axs) := by
  induction axs with
  | nil => cases h
  | cons x rest ih =>
    simp only [classifyProfile]
    cases h with
    | head => exact tierLe_join_left _ _
    | tail _ hmem => exact tierLe_trans (ih hmem) (tierLe_join_right _ _)

/--
**Subset Monotonicity Theorem for Axiom-Profile Classification:**
If every axiom in `axs1` occurs in `axs2`, then `classifyProfile axs1 ≤ classifyProfile axs2`.
Adding axioms can NEVER upgrade a claim's constructive certification tier!
-/
theorem classifyProfile_monotone {axs1 axs2 : List AxiomId}
    (hSub : ∀ a, a ∈ axs1 → a ∈ axs2) :
    tierLe (classifyProfile axs1) (classifyProfile axs2) := by
  induction axs1 with
  | nil =>
    cases classifyProfile axs2 <;> decide
  | cons x rest ih =>
    simp only [classifyProfile]
    rw [tierJoin_le_iff]
    exact ⟨classifyAxiom_le_profile (hSub x (List.Mem.head rest)),
           ih (fun a ha => hSub a (List.Mem.tail x ha))⟩

/-- Compositional Join Law: combining two axiom lists joins their certification tiers. -/
theorem classifyProfile_append (axs1 axs2 : List AxiomId) :
    classifyProfile (axs1 ++ axs2) = tierJoin (classifyProfile axs1) (classifyProfile axs2) := by
  induction axs1 with
  | nil =>
    simp only [List.nil_append, classifyProfile, tierJoin_tier0_left]
  | cons x rest ih =>
    simp only [List.cons_append, classifyProfile, ih, tierJoin_assoc]

/-- Combined Soundness Theorem for `classifyAudit`:
`classifyAudit axs decls = .Tier0_PureInit` iff every axiom is in `{propext, Quot.sound}`
AND every audited declaration passes the fail-closed `isDeclSafe` filter. -/
theorem classifyAudit_tier0_iff (axs : List AxiomId) (decls : List DeclMeta) :
    classifyAudit axs decls = .Tier0_PureInit ↔
    (∀ a ∈ axs, a = .axPropext ∨ a = .axQuotSound) ∧ (∀ d ∈ decls, isDeclSafe d = true) := by
  unfold classifyAudit
  cases hall : decls.all isDeclSafe with
  | true =>
    simp only [↓reduceIte, classifyProfile_tier0_iff]
    have hmem : ∀ d ∈ decls, isDeclSafe d = true := List.all_eq_true.mp hall
    exact ⟨fun h => ⟨h, hmem⟩, fun ⟨h, _⟩ => h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨_, hsafe⟩
      have ht := List.all_eq_true.mpr hsafe
      rw [hall] at ht; cases ht

/-- Combined Monotonicity Theorem for `classifyAudit`. -/
theorem classifyAudit_monotone {axs1 axs2 : List AxiomId} {decls1 decls2 : List DeclMeta}
    (hAxs : ∀ a, a ∈ axs1 → a ∈ axs2)
    (hDecls : ∀ d, d ∈ decls1 → d ∈ decls2) :
    tierLe (classifyAudit axs1 decls1) (classifyAudit axs2 decls2) := by
  unfold classifyAudit
  cases h2 : decls2.all isDeclSafe with
  | true =>
    have h1 : decls1.all isDeclSafe = true := by
      rw [List.all_eq_true]
      intro d hd
      exact List.all_eq_true.mp h2 d (hDecls d hd)
    simp only [h1, ↓reduceIte]
    exact classifyProfile_monotone hAxs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (if decls1.all isDeclSafe = true then classifyProfile axs1 else AxiomTier.Rejected_Unsound) <;>
      decide

-- ============================================================
-- Part 4: Semantic Non-Vacuity Witness Guard (`CertifiedClaim`)
-- ============================================================

/--
A **Non-Vacuous Certified Quantified Claim** bundles both:
1. the universal implication `∀ x : α, P x → Q x`, AND
2. an explicit constructive witness `witness : α` satisfying `P witness`,
ruling out all vacuous `False → Q` or contradictory-premise theorems.
-/
structure CertifiedClaim (α : Type) (P Q : α → Prop) where
  soundness : ∀ x : α, P x → Q x
  witness : α
  witness_valid : P witness

/-- Every certified claim constructively realizes a witness satisfying both `P` and `Q`. -/
theorem certifiedClaim_realizes {α : Type} {P Q : α → Prop} (c : CertifiedClaim α P Q) :
    ∃ x : α, P x ∧ Q x :=
  ⟨c.witness, c.witness_valid, c.soundness c.witness c.witness_valid⟩

/-- Witness-field sanity check: a `CertifiedClaim` with premise `fun _ => False` cannot be
constructed, because its `witness_valid` field would be a proof of `False`. This holds by
construction of `CertifiedClaim`; it records that the structure has no vacuous inhabitant. -/
theorem false_premise_no_certified_claim (α : Type) (Q : α → Prop) :
    CertifiedClaim α (fun _ => False) Q → False :=
  fun c => c.witness_valid

/-- Witness-field sanity check: if `P1 ∧ P2` is unsatisfiable, no `CertifiedClaim` with that
premise exists, again directly from the `witness_valid` field. -/
theorem contradictory_premise_no_certified_claim {α : Type} {P1 P2 Q : α → Prop}
    (hContra : ∀ x, ¬ (P1 x ∧ P2 x)) :
    CertifiedClaim α (fun x => P1 x ∧ P2 x) Q → False :=
  fun c => hContra c.witness c.witness_valid

/-- **Cut-Composition Preserves Non-Vacuity:**
Composing a certified claim `P → Q` with a valid implication `Q → R` yields a
non-vacuous certified claim `P → R`. -/
def certifiedClaim_cut_compose {α : Type} {P Q R : α → Prop}
    (c : CertifiedClaim α P Q) (hQR : ∀ x, Q x → R x) : CertifiedClaim α P R where
  soundness := fun x hx => hQR x (c.soundness x hx)
  witness := c.witness
  witness_valid := c.witness_valid

/-- **Two-Sided Countermodel Duality:**
Existence of a countermodel `(P x ∧ ¬ Q x)` excludes any `CertifiedClaim α P Q`. -/
theorem certifiedClaim_countermodel_exclusion {α : Type} {P Q : α → Prop}
    (hCounter : ∃ x, P x ∧ ¬ Q x) : CertifiedClaim α P Q → False := by
  intro c
  obtain ⟨x, hxP, hxNotQ⟩ := hCounter
  exact hxNotQ (c.soundness x hxP)

-- ============================================================
-- Part 5: Decidable Syntactic + Witness Non-Vacuity Guard (`R4/R5/R6/R7`)
-- ============================================================

/-- Propositional expression syntax for formal theorem premises and goals. -/
inductive PropExpr where
  | tt
  | ff
  | atom (id : Nat)
  | not (e : PropExpr)
  | and (e1 e2 : PropExpr)
  | or (e1 e2 : PropExpr)
  | imp (e1 e2 : PropExpr)
  deriving DecidableEq, Repr

/-- Exact boolean evaluation of `PropExpr` under a witness assignment `env`. -/
def evalExpr (env : Nat → Bool) : PropExpr → Bool
  | .tt => true
  | .ff => false
  | .atom k => env k
  | .not e => !(evalExpr env e)
  | .and e1 e2 => evalExpr env e1 && evalExpr env e2
  | .or e1 e2 => evalExpr env e1 || evalExpr env e2
  | .imp e1 e2 => !(evalExpr env e1) || evalExpr env e2

/-- Conjunction evaluation of a premise list under `env`. -/
def evalHyps (env : Nat → Bool) : List PropExpr → Bool
  | [] => true
  | h :: hs => evalExpr env h && evalHyps env hs

theorem evalHyps_eq_true_iff (env : Nat → Bool) (hs : List PropExpr) :
    evalHyps env hs = true ↔ ∀ h ∈ hs, evalExpr env h = true := by
  induction hs with
  | nil =>
    constructor
    · intro _ h hm; cases hm
    · intro _; rfl
  | cons x rest ih =>
    simp only [evalHyps, Bool.and_eq_true]
    constructor
    · rintro ⟨hx, hr⟩ h hm
      cases hm with
      | head => exact hx
      | tail _ hmem => exact ih.mp hr h hmem
    · intro hall
      exact ⟨hall x (List.Mem.head rest), ih.mpr (fun h hm => hall h (List.Mem.tail x hm))⟩

theorem evalHyps_append (env : Nat → Bool) (hs1 hs2 : List PropExpr) :
    evalHyps env (hs1 ++ hs2) = (evalHyps env hs1 && evalHyps env hs2) := by
  induction hs1 with
  | nil => simp [evalHyps]
  | cons x rest ih => simp [evalHyps, ih, Bool.and_assoc]

/-- Decidable duplicate-free checker on lists. -/
def noDupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupBool xs

/-- `noDupBool` decides `List.Pairwise (· ≠ ·)`. -/
theorem noDupBool_iff_pairwise {α : Type} [DecidableEq α] (l : List α) :
    noDupBool l = true ↔ List.Pairwise (· ≠ ·) l := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => rfl⟩
  | cons x xs ih =>
    simp only [noDupBool, Bool.and_eq_true, Bool.not_eq_true', List.pairwise_cons]
    constructor
    · rintro ⟨hc, hr⟩
      refine ⟨fun y hy hxy => ?_, ih.mp hr⟩
      subst hxy
      have h : xs.contains x = true := List.elem_eq_true_of_mem hy
      rw [hc] at h
      cases h
    · rintro ⟨hne, hr⟩
      refine ⟨?_, ih.mpr hr⟩
      cases hc : xs.contains x with
      | false => rfl
      | true => exact absurd rfl (hne x (List.mem_of_elem_eq_true hc))

/-- Structured formal statement with premises `hyps` and conclusion `goal`. -/
structure FormalStmt where
  hyps : List PropExpr
  goal : PropExpr
  deriving DecidableEq, Repr

/--
**Decidable Non-Vacuity Guard (`R4/R5/R6/R7` + satisfiability witness):**
accepts a statement `s` with witness valuation `w` iff
- `R4`: `s.goal` does not occur verbatim in `s.hyps` (no self-assumption),
- `R5`: `.ff` does not occur in `s.hyps` (no explicit `False` premise),
- `R6`: `s.hyps` has no duplicate premises,
- `R7`: `s.goal ≠ .tt` (syntactic check only: it rejects the literal `.tt` goal and nothing else;
  semantically valid goals such as `or (atom 0) (not (atom 0))` are not rejected, see
  `r7_syntactic_scope`),
- witness: `evalHyps w s.hyps = true`, so the premises are jointly satisfiable.
-/
def checkNonVacuousStmt (s : FormalStmt) (w : Nat → Bool) : Bool :=
  !(s.hyps.contains s.goal) &&
  !(s.hyps.contains .ff) &&
  noDupBool s.hyps &&
  (s.goal != .tt) &&
  evalHyps w s.hyps

/-- Soundness of the decidable non-vacuity guard, including the `R6` no-duplicate conclusion. -/
theorem nonVacuousStmt_sound (s : FormalStmt) (w : Nat → Bool)
    (hOk : checkNonVacuousStmt s w = true) :
    s.goal ∉ s.hyps ∧
    PropExpr.ff ∉ s.hyps ∧
    List.Pairwise (· ≠ ·) s.hyps ∧
    s.goal ≠ .tt ∧
    (∀ h ∈ s.hyps, evalExpr w h = true) := by
  unfold checkNonVacuousStmt at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hOk
  rcases hOk with ⟨⟨⟨⟨hR4, hR5⟩, hR6⟩, hR7⟩, hSat⟩
  refine ⟨?_, ?_, (noDupBool_iff_pairwise s.hyps).mp hR6, hR7,
    (evalHyps_eq_true_iff w s.hyps).mp hSat⟩
  · intro hmem
    have hc : s.hyps.contains s.goal = true := List.elem_eq_true_of_mem hmem
    rw [hc] at hR4; cases hR4
  · intro hmem
    have hc : s.hyps.contains PropExpr.ff = true := List.elem_eq_true_of_mem hmem
    rw [hc] at hR5; cases hR5

/-- **R5 Rejection Theorem:** any statement with `.ff` in its premises is rejected for every witness. -/
theorem false_premise_always_rejected (s : FormalStmt) (hFF : PropExpr.ff ∈ s.hyps)
    (w : Nat → Bool) : checkNonVacuousStmt s w = false := by
  cases h : checkNonVacuousStmt s w with
  | false => rfl
  | true => exact absurd hFF (nonVacuousStmt_sound s w h).2.1

/-- **Round-Square Rejection Theorem:** any statement containing both `atom k` and
`not (atom k)` as premises is rejected for every witness. -/
theorem round_square_always_rejected (s : FormalStmt) (k : Nat)
    (hPos : PropExpr.atom k ∈ s.hyps) (hNeg : PropExpr.not (.atom k) ∈ s.hyps)
    (w : Nat → Bool) : checkNonVacuousStmt s w = false := by
  cases h : checkNonVacuousStmt s w with
  | false => rfl
  | true =>
    have hSat := (nonVacuousStmt_sound s w h).2.2.2.2
    have h1 : evalExpr w (.atom k) = true := hSat (.atom k) hPos
    have h2 : evalExpr w (.not (.atom k)) = true := hSat (.not (.atom k)) hNeg
    simp only [evalExpr] at h1 h2
    rw [h1] at h2
    cases h2

/-- **R4 Rejection Theorem:** any self-assuming statement (`goal ∈ hyps`) is rejected for every witness. -/
theorem self_assumption_always_rejected (s : FormalStmt) (hSelf : s.goal ∈ s.hyps)
    (w : Nat → Bool) : checkNonVacuousStmt s w = false := by
  cases h : checkNonVacuousStmt s w with
  | false => rfl
  | true => exact absurd hSelf (nonVacuousStmt_sound s w h).1

/-- **R6 Rejection Theorem:** a statement whose premise list contains a duplicate pair at
any positions (`hyps = pre ++ e :: post` with `e ∈ post`) is rejected for every witness. -/
theorem dup_premise_always_rejected (s : FormalStmt) (pre post : List PropExpr) (e : PropExpr)
    (hSplit : s.hyps = pre ++ e :: post) (hDup : e ∈ post) (w : Nat → Bool) :
    checkNonVacuousStmt s w = false := by
  cases h : checkNonVacuousStmt s w with
  | false => rfl
  | true =>
    have hPw := (nonVacuousStmt_sound s w h).2.2.1
    rw [hSplit, List.pairwise_append, List.pairwise_cons] at hPw
    exact absurd rfl (hPw.2.1.1 e hDup)

/-- **Cut-Composition Witness Preservation:** combining two satisfied premise lists preserves satisfiability. -/
theorem cut_preserves_witness_sat (w : Nat → Bool) (hyps1 hyps2 : List PropExpr)
    (h1 : evalHyps w hyps1 = true) (h2 : evalHyps w hyps2 = true) :
    evalHyps w (hyps1 ++ hyps2) = true := by
  rw [evalHyps_append, h1, h2]
  rfl

/-- Concrete positive instance: modus ponens passes `checkNonVacuousStmt`. -/
theorem valid_modus_ponens_accepted :
    checkNonVacuousStmt ⟨[.atom 0, .imp (.atom 0) (.atom 1)], .atom 1⟩ (fun _ => true) = true := by
  decide

/-- Propositional skeleton of the polymatroid fibring drop: four determinacy premises
(atoms `0..3`) and the drop conclusion (atom `4`). Accepted with the all-true witness. -/
theorem fibring_skeleton_accepted :
    checkNonVacuousStmt
      ⟨[.atom 0, .atom 1, .atom 2, .atom 3,
        .imp (.and (.and (.atom 0) (.atom 1)) (.and (.atom 2) (.atom 3))) (.atom 4)], .atom 4⟩
      (fun _ => true) = true := by
  decide

/-- Concrete instances of each rejection rule (`R4`, `R5`, `R6` with a non-adjacent duplicate,
`R7`, and an unsatisfiable premise pair). -/
theorem concrete_rejections :
    checkNonVacuousStmt ⟨[.atom 0, .atom 1], .atom 1⟩ (fun _ => true) = false ∧
    checkNonVacuousStmt ⟨[.ff, .atom 0], .atom 1⟩ (fun _ => true) = false ∧
    checkNonVacuousStmt ⟨[.atom 0, .atom 2, .atom 0], .atom 1⟩ (fun _ => true) = false ∧
    checkNonVacuousStmt ⟨[.atom 0], .tt⟩ (fun _ => true) = false ∧
    checkNonVacuousStmt ⟨[.atom 0, .not (.atom 0)], .atom 1⟩ (fun _ => true) = false := by
  decide

/-- **Scope of `R7`:** the check is syntactic. A tautological goal that is not literally `.tt`
(here `atom 0 ∨ ¬ atom 0`) is accepted, so `R7` does not detect semantic tautologies. -/
theorem r7_syntactic_scope :
    checkNonVacuousStmt ⟨[.atom 1], .or (.atom 0) (.not (.atom 0))⟩ (fun _ => true) = true := by
  decide

end MetaObserverShield
