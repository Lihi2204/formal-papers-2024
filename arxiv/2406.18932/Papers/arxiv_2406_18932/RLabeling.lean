module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_18932.TopChains

/-!
# Edge Labelings, Interval Maximal Chains, $R$-Labelings, and Descent Sets

This module formalizes edge labelings, interval maximal chains, $R$-labelings, positive
$R$-labelings, descent sets, isolated descents, and `OrderIso` invariance for graded bounded
posets.

## Main declarations

- `Papers.«arxiv-2406.18932».EdgeLabeling`,
  `Papers.«arxiv-2406.18932».IntervalMaxChain`,
  `Papers.«arxiv-2406.18932».MaxChain`,
  `Papers.«arxiv-2406.18932».IsRLabeling`,
  `Papers.«arxiv-2406.18932».IsPosRLabeling`,
  `Papers.«arxiv-2406.18932».shiftPosLabel`: edge labelings, saturated chains in graded
  intervals, and (positive) $R$-labelings.
- `Papers.«arxiv-2406.18932».MaxChain.desSet`,
  `Papers.«arxiv-2406.18932».MaxChain.des`,
  `Papers.«arxiv-2406.18932».IsIsolatedDes`: 1-based descent sets of maximal chains and the
  isolated-descent predicate.
- `Papers.«arxiv-2406.18932».EdgeLabeling.comap`,
  `Papers.«arxiv-2406.18932».IntervalMaxChain.orderIsoEquiv`,
  `Papers.«arxiv-2406.18932».MaxChain.orderIsoEquiv`: `OrderIso` pullback and transport of
  $R$-labelings and descent sets.

## Source correspondence

In `24-06_Stu.tex`:

- Lines 193--196, 286, 327 ($R$-labelings, maximal chains, descent sets, isolated descents):
  `EdgeLabeling`, `IntervalMaxChain`, `MaxChain`, `IsRLabeling`, `IsPosRLabeling`,
  `MaxChain.desSet`, `MaxChain.des`, `IsIsolatedDes`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Edge Labelings, Interval Maximal Chains, and $R$-Labelings -/

/-- An edge labeling of a poset `P` assigns a natural number to every covering relation
`u ⋖ v`. -/
@[expose] def EdgeLabeling (P : Type*) [PartialOrder P] : Type _ :=
  ⦃u v : P⦄ → u ⋖ v → ℕ

/-- Extensionality for `EdgeLabeling P`. -/
@[ext]
theorem EdgeLabeling.ext {P : Type*} [PartialOrder P] {lam₁ lam₂ : EdgeLabeling P}
    (h : ∀ ⦃u v : P⦄ (hcov : u ⋖ v), lam₁ hcov = lam₂ hcov) : lam₁ = lam₂ := by
  funext u v hcov
  exact h hcov

private lemma edgeLabel_eq_of_eq {P : Type*} [PartialOrder P] (lam : EdgeLabeling P)
    {u₁ u₂ v₁ v₂ : P} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : u₁ ⋖ v₁) (h₂ : u₂ ⋖ v₂) :
    lam h₁ = lam h₂ := by
  subst hu hv; rfl

/-- A saturated covering chain from `u` to `v` in an `ℕ`-graded poset `P`, indexed by
`Fin (grade ℕ v - grade ℕ u + 1)`. -/
@[expose] def IntervalMaxChain (P : Type*) [PartialOrder P] [GradeOrder ℕ P] (u v : P) :
    Type _ :=
  {c : Fin (grade ℕ v - grade ℕ u + 1) → P //
    c 0 = u ∧ c ⟨grade ℕ v - grade ℕ u, Nat.lt_succ_self _⟩ = v ∧
      ∀ i : Fin (grade ℕ v - grade ℕ u), c i.castSucc ⋖ c i.succ}

/-- A maximal chain from `⊥` to `⊤` in a graded bounded poset `P`, with edge index type
definitionally equal to `Fin (totalRank P)`. -/
abbrev MaxChain (P : Type*) [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P] : Type _ :=
  IntervalMaxChain P (⊥ : P) (⊤ : P)

namespace IntervalMaxChain

section Basic

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]

/-- Extensionality for `IntervalMaxChain P u v`. -/
@[ext]
theorem ext {u v : P} {c₁ c₂ : IntervalMaxChain P u v} (h : c₁.1 = c₂.1) : c₁ = c₂ :=
  Subtype.ext h

/-- Finiteness of `IntervalMaxChain P u v` when `P` is finite. -/
instance instFiniteIntervalMaxChain [Finite P] {u v : P} :
    Finite (IntervalMaxChain P u v) :=
  Subtype.finite

/-- Decidable equality on `IntervalMaxChain P u v` when `P` has decidable equality. -/
instance instDecidableEqIntervalMaxChain [DecidableEq P] {u v : P} :
    DecidableEq (IntervalMaxChain P u v) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- Starting vertex `c.1 0 = u` of an interval maximal chain. -/
@[simp]
theorem apply_zero {u v : P} (c : IntervalMaxChain P u v) : c.1 0 = u :=
  c.2.1

/-- Ending vertex `c.1 ⟨grade ℕ v - grade ℕ u, _⟩ = v` of an interval maximal chain. -/
@[simp]
theorem apply_last {u v : P} (c : IntervalMaxChain P u v) :
    c.1 ⟨grade ℕ v - grade ℕ u, Nat.lt_succ_self _⟩ = v :=
  c.2.2.1

/-- Adjacent vertices along `c` form a covering relation. -/
theorem covBy {u v : P} (c : IntervalMaxChain P u v) (i : Fin (grade ℕ v - grade ℕ u)) :
    c.1 i.castSucc ⋖ c.1 i.succ :=
  c.2.2.2 i

/-- Every vertex along `c : IntervalMaxChain P u v` has grade `grade ℕ u + i.1`. -/
theorem grade_apply {u v : P} (c : IntervalMaxChain P u v)
    (i : Fin (grade ℕ v - grade ℕ u + 1)) :
    grade ℕ (c.1 i) = grade ℕ u + i.1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact congrArg (grade ℕ) c.apply_zero
  | succ m ih =>
    have hm : m < grade ℕ v - grade ℕ u := Nat.lt_of_succ_lt_succ hk
    have hcov := c.covBy ⟨m, hm⟩
    have hg := Nat.covBy_iff_add_one_eq.mp (CovBy.grade (𝕆 := ℕ) hcov)
    have hih := ih (hm.trans (Nat.lt_succ_self _))
    change grade ℕ (c.1 ⟨m + 1, hk⟩) = grade ℕ u + (m + 1)
    change grade ℕ (c.1 ⟨m, hm.trans (Nat.lt_succ_self _)⟩) = grade ℕ u + m at hih
    change grade ℕ (c.1 ⟨m, _⟩) + 1 = grade ℕ (c.1 ⟨m + 1, _⟩) at hg
    omega

/-- The vertex map `c.1` of an interval maximal chain is strictly monotone. -/
theorem strictMono {u v : P} (c : IntervalMaxChain P u v) : StrictMono c.1 :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ (c.covBy i).lt

/-- The vertex map `c.1` of an interval maximal chain is monotone. -/
theorem mono {u v : P} (c : IntervalMaxChain P u v) : Monotone c.1 :=
  c.strictMono.monotone

/-- Existence of `c : IntervalMaxChain P u v` forces `u ≤ v`. -/
theorem le {u v : P} (c : IntervalMaxChain P u v) : u ≤ v := by
  have h := c.mono (show (0 : Fin (grade ℕ v - grade ℕ u + 1)) ≤
    ⟨grade ℕ v - grade ℕ u, Nat.lt_succ_self _⟩ from Fin.zero_le _)
  simpa [c.apply_zero, c.apply_last] using h

/-- Every vertex of `c : IntervalMaxChain P u v` lies in `[u, v]`. -/
theorem mem_Icc {u v : P} (c : IntervalMaxChain P u v)
    (i : Fin (grade ℕ v - grade ℕ u + 1)) : u ≤ c.1 i ∧ c.1 i ≤ v :=
  ⟨by simpa [c.apply_zero] using c.mono (Fin.zero_le i),
   by
     have hi : i ≤ ⟨grade ℕ v - grade ℕ u, Nat.lt_succ_self _⟩ :=
       Fin.le_def.mpr (Nat.lt_succ_iff.mp i.2)
     simpa [c.apply_last] using c.mono hi⟩

/-- The unique zero-length interval maximal chain from `u` to `u`. -/
def refl (u : P) : IntervalMaxChain P u u :=
  ⟨fun _ ↦ u, rfl, rfl, fun i ↦ Fin.elim0 (Fin.cast (Nat.sub_self _) i)⟩

/-- Value of `IntervalMaxChain.refl u` at any index. -/
@[simp]
theorem refl_apply (u : P) (i : Fin (grade ℕ u - grade ℕ u + 1)) : (refl u).1 i = u := by
  rw [refl]

/-- The sequence of edge labels along `c : IntervalMaxChain P u v` under `lam`. -/
def edgeLabel {u v : P} (c : IntervalMaxChain P u v) (lam : EdgeLabeling P)
    (i : Fin (grade ℕ v - grade ℕ u)) : ℕ :=
  lam (c.2.2.2 i)

/-- Unfolding equation for `IntervalMaxChain.edgeLabel`. -/
theorem edgeLabel_def {u v : P} (c : IntervalMaxChain P u v) (lam : EdgeLabeling P)
    (i : Fin (grade ℕ v - grade ℕ u)) :
    c.edgeLabel lam i = lam (c.2.2.2 i) := by
  rw [edgeLabel]

/-- `c.IsWeaklyInc lam` holds when the edge labels `c.edgeLabel lam` are weakly increasing. -/
def IsWeaklyInc {u v : P} (c : IntervalMaxChain P u v) (lam : EdgeLabeling P) : Prop :=
  Monotone (c.edgeLabel lam)

/-- Unfolding equivalence for `IntervalMaxChain.IsWeaklyInc`. -/
theorem isWeaklyInc_def {u v : P} {c : IntervalMaxChain P u v} {lam : EdgeLabeling P} :
    c.IsWeaklyInc lam ↔ Monotone (c.edgeLabel lam) := by
  rw [IsWeaklyInc]

/-- `c.IsStrictlyDec lam` holds when the edge labels `c.edgeLabel lam` are strictly decreasing. -/
def IsStrictlyDec {u v : P} (c : IntervalMaxChain P u v) (lam : EdgeLabeling P) : Prop :=
  StrictAnti (c.edgeLabel lam)

/-- Unfolding equivalence for `IntervalMaxChain.IsStrictlyDec`. -/
theorem isStrictlyDec_def {u v : P} {c : IntervalMaxChain P u v} {lam : EdgeLabeling P} :
    c.IsStrictlyDec lam ↔ StrictAnti (c.edgeLabel lam) := by
  rw [IsStrictlyDec]

private lemma monotone_fin_iff_adj : ∀ {d : ℕ} (f : Fin d → ℕ),
    Monotone f ↔
      ∀ i : Fin (d - 1), f ⟨i.1, Nat.lt_of_lt_pred i.2⟩ ≤ f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
  | 0, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ a ↦ Fin.elim0 a⟩
  | _ + 1, f => (Fin.monotone_iff_le_succ (f := f)).trans
      ⟨fun h i ↦ h i, fun h i ↦ h i⟩

private lemma strictAnti_fin_iff_adj : ∀ {d : ℕ} (f : Fin d → ℕ),
    StrictAnti f ↔
      ∀ i : Fin (d - 1), f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ < f ⟨i.1, Nat.lt_of_lt_pred i.2⟩
  | 0, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ a ↦ Fin.elim0 a⟩
  | _ + 1, f => (Fin.strictAnti_iff_succ_lt (f := f)).trans
      ⟨fun h i ↦ h i, fun h i ↦ h i⟩

/-- Adjacent-label characterization of `IsWeaklyInc`. -/
theorem isWeaklyInc_iff_adj {u v : P} {c : IntervalMaxChain P u v} {lam : EdgeLabeling P} :
    c.IsWeaklyInc lam ↔
      ∀ i : Fin (grade ℕ v - grade ℕ u - 1),
        c.edgeLabel lam ⟨i.1, Nat.lt_of_lt_pred i.2⟩ ≤
          c.edgeLabel lam ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
  rw [isWeaklyInc_def]
  exact monotone_fin_iff_adj (c.edgeLabel lam)

/-- Adjacent-label characterization of `IsStrictlyDec`. -/
theorem isStrictlyDec_iff_adj {u v : P} {c : IntervalMaxChain P u v} {lam : EdgeLabeling P} :
    c.IsStrictlyDec lam ↔
      ∀ i : Fin (grade ℕ v - grade ℕ u - 1),
        c.edgeLabel lam ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ <
          c.edgeLabel lam ⟨i.1, Nat.lt_of_lt_pred i.2⟩ := by
  rw [isStrictlyDec_def]
  exact strictAnti_fin_iff_adj (c.edgeLabel lam)

end Basic

end IntervalMaxChain

/-- An edge labeling `lam` of an `ℕ`-graded poset `P` is an **$R$-labeling** if every interval
`[u, v]` (`u ≤ v`) contains a unique weakly increasing maximal chain. -/
def IsRLabeling (P : Type*) [PartialOrder P] [GradeOrder ℕ P] (lam : EdgeLabeling P) : Prop :=
  ∀ ⦃u v : P⦄, u ≤ v → ∃! c : IntervalMaxChain P u v, c.IsWeaklyInc lam

/-- Unfolding equivalence for `IsRLabeling`. -/
theorem isRLabeling_def {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    {lam : EdgeLabeling P} :
    IsRLabeling P lam ↔ ∀ ⦃u v : P⦄, u ≤ v → ∃! c : IntervalMaxChain P u v, c.IsWeaklyInc lam := by
  rw [IsRLabeling]

/-- An edge labeling `lam` is a **positive $R$-labeling** if it is an $R$-labeling and takes
strictly positive values on every covering relation. -/
def IsPosRLabeling (P : Type*) [PartialOrder P] [GradeOrder ℕ P] (lam : EdgeLabeling P) : Prop :=
  IsRLabeling P lam ∧ ∀ ⦃u v : P⦄ (h : u ⋖ v), 0 < lam h

/-- Unfolding equivalence for `IsPosRLabeling`. -/
theorem isPosRLabeling_def {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    {lam : EdgeLabeling P} :
    IsPosRLabeling P lam ↔ IsRLabeling P lam ∧ ∀ ⦃u v : P⦄ (h : u ⋖ v), 0 < lam h := by
  rw [IsPosRLabeling]

/-- Extracting the underlying `IsRLabeling` property from `IsPosRLabeling`. -/
theorem IsPosRLabeling.isRLabeling {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    {lam : EdgeLabeling P} (h : IsPosRLabeling P lam) : IsRLabeling P lam := by
  rw [isPosRLabeling_def] at h; exact h.1

/-- Extracting positivity on covers from `IsPosRLabeling`. -/
theorem IsPosRLabeling.pos {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    {lam : EdgeLabeling P} (h : IsPosRLabeling P lam) {u v : P} (hcov : u ⋖ v) : 0 < lam hcov := by
  rw [isPosRLabeling_def] at h; exact h.2 hcov

/-- Shifting every edge label by `+ 1` to obtain a positive edge labeling. -/
def shiftPosLabel {P : Type*} [PartialOrder P] (lam : EdgeLabeling P) : EdgeLabeling P :=
  fun _ _ h ↦ lam h + 1

/-- Evaluation of `shiftPosLabel lam` on a covering relation. -/
@[simp]
theorem shiftPosLabel_apply {P : Type*} [PartialOrder P] (lam : EdgeLabeling P)
    {u v : P} (h : u ⋖ v) : shiftPosLabel lam h = lam h + 1 := by
  rw [shiftPosLabel]

/-- `IsWeaklyInc` is unchanged under `shiftPosLabel`. -/
@[simp]
theorem IntervalMaxChain.isWeaklyInc_shiftPosLabel_iff {P : Type*} [PartialOrder P]
    [GradeOrder ℕ P] {u v : P} (c : IntervalMaxChain P u v) (lam : EdgeLabeling P) :
    c.IsWeaklyInc (shiftPosLabel lam) ↔ c.IsWeaklyInc lam := by
  simp only [IntervalMaxChain.isWeaklyInc_def, Monotone, IntervalMaxChain.edgeLabel_def,
    shiftPosLabel_apply, add_le_add_iff_right]

/-- `IsStrictlyDec` is unchanged under `shiftPosLabel`. -/
@[simp]
theorem IntervalMaxChain.isStrictlyDec_shiftPosLabel_iff {P : Type*} [PartialOrder P]
    [GradeOrder ℕ P] {u v : P} (c : IntervalMaxChain P u v) (lam : EdgeLabeling P) :
    c.IsStrictlyDec (shiftPosLabel lam) ↔ c.IsStrictlyDec lam := by
  simp only [IntervalMaxChain.isStrictlyDec_def, StrictAnti, IntervalMaxChain.edgeLabel_def,
    shiftPosLabel_apply, add_lt_add_iff_right]

/-- Shifting any $R$-labeling by `+ 1` yields a positive $R$-labeling. -/
theorem IsRLabeling.shiftPos {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    {lam : EdgeLabeling P} (h : IsRLabeling P lam) :
    IsPosRLabeling P (shiftPosLabel lam) := by
  rw [isPosRLabeling_def]
  refine ⟨fun u v huv ↦ ?_, fun _ _ _ ↦ Nat.succ_pos _⟩
  obtain ⟨c, hc, huniq⟩ := h huv
  exact ⟨c, (c.isWeaklyInc_shiftPosLabel_iff lam).mpr hc,
    fun c' hc' ↦ huniq c' ((c'.isWeaklyInc_shiftPosLabel_iff lam).mp hc')⟩

section DescentSet

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]

/-- The 1-based descent set $\mathrm{Des}(F) = \{i \in \{1, \dots, n-1\} \mid \lambda_i >
\lambda_{i+1}\}$ of a maximal chain `F : MaxChain P` with respect to `lam`. -/
def MaxChain.desSet (F : MaxChain P) (lam : EdgeLabeling P) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin (totalRank P - 1) ↦
    F.edgeLabel lam ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ <
      F.edgeLabel lam ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩).image (·.1 + 1)

/-- Unfolding equation for `MaxChain.desSet`. -/
theorem MaxChain.desSet_def (F : MaxChain P) (lam : EdgeLabeling P) :
    F.desSet lam =
      (Finset.univ.filter fun i : Fin (totalRank P - 1) ↦
        F.edgeLabel lam ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ <
          F.edgeLabel lam ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩).image (·.1 + 1) := by
  rw [MaxChain.desSet]

/-- Number of descents $\mathrm{des}(F) = |\mathrm{Des}(F)|$ of a maximal chain `F`. -/
def MaxChain.des (F : MaxChain P) (lam : EdgeLabeling P) : ℕ :=
  (F.desSet lam).card

/-- Unfolding equation for `MaxChain.des`. -/
theorem MaxChain.des_def (F : MaxChain P) (lam : EdgeLabeling P) :
    F.des lam = (F.desSet lam).card := by
  rw [MaxChain.des]

/-- A descent set `S : Finset ℕ` is isolated if `i ∈ S` implies `i + 1 ∉ S`. -/
def IsIsolatedDes (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, i + 1 ∉ S

/-- Unfolding equivalence for `IsIsolatedDes`. -/
theorem isIsolatedDes_def {S : Finset ℕ} : IsIsolatedDes S ↔ ∀ i ∈ S, i + 1 ∉ S := by
  rw [IsIsolatedDes]

/-- Membership characterization for `MaxChain.desSet`. -/
theorem MaxChain.mem_desSet_iff {F : MaxChain P} {lam : EdgeLabeling P} {k : ℕ} :
    k ∈ F.desSet lam ↔
      1 ≤ k ∧ ∃ hk2 : k < totalRank P,
        F.edgeLabel lam ⟨k, hk2⟩ <
          F.edgeLabel lam ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk2⟩ := by
  rw [MaxChain.desSet_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hi
    have h2 : (⟨i.1 + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i.1 + 1) 1)
        (Nat.add_lt_of_lt_sub i.2)⟩ : Fin (grade ℕ (⊤ : P) - grade ℕ (⊥ : P))) =
        ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩ := Fin.ext (Nat.add_sub_cancel i.1 1)
    exact ⟨Nat.succ_pos i.1, Nat.add_lt_of_lt_sub i.2,
      lt_of_lt_of_eq hlt (congrArg (F.edgeLabel lam) h2.symm)⟩
  · rintro ⟨hk1, hk2, hlt⟩
    have hi : k - 1 < totalRank P - 1 := Nat.sub_lt_sub_right hk1 hk2
    have h1 : (⟨(k - 1) + 1, Nat.add_lt_of_lt_sub hi⟩ :
        Fin (grade ℕ (⊤ : P) - grade ℕ (⊥ : P))) = ⟨k, hk2⟩ :=
      Fin.ext (Nat.sub_add_cancel hk1)
    refine ⟨⟨k - 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Nat.sub_add_cancel hk1⟩
    exact lt_of_eq_of_lt (congrArg (F.edgeLabel lam) h1) hlt

/-- Membership characterization for `i.1 + 1 ∈ F.desSet lam` when `i : Fin (totalRank P - 1)`. -/
@[simp]
theorem MaxChain.succ_mem_desSet_iff {F : MaxChain P} {lam : EdgeLabeling P}
    {i : Fin (totalRank P - 1)} :
    i.1 + 1 ∈ F.desSet lam ↔
      F.edgeLabel lam ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ <
        F.edgeLabel lam ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩ := by
  rw [MaxChain.mem_desSet_iff]
  constructor
  · rintro ⟨_, hk2, hlt⟩
    have h2 : (⟨i.1 + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i.1 + 1) 1) hk2⟩ :
        Fin (grade ℕ (⊤ : P) - grade ℕ (⊥ : P))) = ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩ :=
      Fin.ext (Nat.add_sub_cancel i.1 1)
    exact lt_of_lt_of_eq hlt (congrArg (F.edgeLabel lam) h2)
  · intro hlt
    have h2 : (⟨i.1 + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i.1 + 1) 1)
        (Nat.add_lt_of_lt_sub i.2)⟩ : Fin (grade ℕ (⊤ : P) - grade ℕ (⊥ : P))) =
        ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩ := Fin.ext (Nat.add_sub_cancel i.1 1)
    exact ⟨Nat.succ_pos i.1, Nat.add_lt_of_lt_sub i.2,
      lt_of_lt_of_eq hlt (congrArg (F.edgeLabel lam) h2.symm)⟩

/-- Every element of `F.desSet lam` lies in `{1, ..., totalRank P - 1}`. -/
theorem MaxChain.mem_desSet_le {F : MaxChain P} {lam : EdgeLabeling P} {k : ℕ}
    (hk : k ∈ F.desSet lam) : 1 ≤ k ∧ k ≤ totalRank P - 1 := by
  obtain ⟨hk1, hk2, _⟩ := MaxChain.mem_desSet_iff.mp hk
  exact ⟨hk1, Nat.le_sub_one_of_lt hk2⟩

/-- Every element of `F.desSet lam` is strictly less than `totalRank P`. -/
theorem MaxChain.mem_desSet_lt {F : MaxChain P} {lam : EdgeLabeling P} {k : ℕ}
    (hk : k ∈ F.desSet lam) : k < totalRank P :=
  (MaxChain.mem_desSet_iff.mp hk).2.1

/-- Characterization of `1 ∉ F.desSet lam`: the first two edge labels are weakly increasing
whenever `1 < totalRank P`. -/
theorem MaxChain.one_notMem_desSet_iff {F : MaxChain P} {lam : EdgeLabeling P} :
    1 ∉ F.desSet lam ↔
      ∀ h : 1 < totalRank P,
        F.edgeLabel lam ⟨0, Nat.zero_lt_one.trans h⟩ ≤ F.edgeLabel lam ⟨1, h⟩ := by
  rw [MaxChain.mem_desSet_iff]
  push Not
  exact ⟨fun h hlt ↦ h le_rfl hlt, fun h _ hlt ↦ h hlt⟩

/-- Shifting edge labels by `+ 1` preserves `MaxChain.desSet`. -/
@[simp]
theorem MaxChain.desSet_shiftPosLabel (F : MaxChain P) (lam : EdgeLabeling P) :
    F.desSet (shiftPosLabel lam) = F.desSet lam := by
  ext k
  simp only [MaxChain.mem_desSet_iff, IntervalMaxChain.edgeLabel_def, shiftPosLabel_apply,
    add_lt_add_iff_right]

/-- Shifting edge labels by `+ 1` preserves `MaxChain.des`. -/
@[simp]
theorem MaxChain.des_shiftPosLabel (F : MaxChain P) (lam : EdgeLabeling P) :
    F.des (shiftPosLabel lam) = F.des lam := by
  rw [MaxChain.des_def, MaxChain.des_def, MaxChain.desSet_shiftPosLabel]

end DescentSet

section OrderIsoTransport

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Pulling back an edge labeling along an order isomorphism `e : P ≃o Q`. -/
def EdgeLabeling.comap (e : P ≃o Q) (lam : EdgeLabeling Q) : EdgeLabeling P :=
  fun _ _ h ↦ lam ((apply_covBy_apply_iff e).mpr h)

/-- Evaluation of `EdgeLabeling.comap e lam` on a covering relation. -/
@[simp]
theorem EdgeLabeling.comap_apply (e : P ≃o Q) (lam : EdgeLabeling Q) {u v : P} (h : u ⋖ v) :
    EdgeLabeling.comap e lam h = lam ((apply_covBy_apply_iff e).mpr h) := by
  rw [EdgeLabeling.comap]

private lemma EdgeLabeling.comap_symm_comap (e : P ≃o Q) (lam : EdgeLabeling Q) :
    EdgeLabeling.comap e.symm (EdgeLabeling.comap e lam) = lam := by
  ext u v hcov
  simp only [EdgeLabeling.comap_apply]
  exact edgeLabel_eq_of_eq lam (e.apply_symm_apply u) (e.apply_symm_apply v) _ _

variable [GradeOrder ℕ P] [GradeOrder ℕ Q]

private def mapIntervalMaxChain (e : P ≃o Q) {u v : P} (c : IntervalMaxChain P u v) :
    IntervalMaxChain Q (e u) (e v) :=
  let hd : grade ℕ (e v) - grade ℕ (e u) = grade ℕ v - grade ℕ u :=
    orderIso_grade_sub_grade_map e c.le
  ⟨fun i ↦ e (c.1 (i.cast (congrArg (· + 1) hd))),
   by simp [Fin.cast, Fin.zero_eta],
   by
     have hidx : (⟨grade ℕ (e v) - grade ℕ (e u), Nat.lt_succ_self _⟩ :
         Fin (grade ℕ (e v) - grade ℕ (e u) + 1)).cast (congrArg (· + 1) hd) =
         ⟨grade ℕ v - grade ℕ u, Nat.lt_succ_self _⟩ := Fin.ext hd
     simp [hidx],
   fun i ↦ (apply_covBy_apply_iff e).mpr (c.2.2.2 (i.cast hd))⟩

/-- Order-isomorphism induced equivalence
`IntervalMaxChain P u v ≃ IntervalMaxChain Q (e u) (e v)`. -/
def IntervalMaxChain.orderIsoEquiv (e : P ≃o Q) {u v : P} :
    IntervalMaxChain P u v ≃ IntervalMaxChain Q (e u) (e v) where
  toFun := mapIntervalMaxChain e
  invFun c' :=
    let hd : grade ℕ (e v) - grade ℕ (e u) = grade ℕ v - grade ℕ u :=
      orderIso_grade_sub_grade_map e (e.map_rel_iff.mp c'.le)
    ⟨fun i ↦ e.symm (c'.1 (i.cast (congrArg (· + 1) hd.symm))),
     by simp [Fin.cast, Fin.zero_eta],
     by
       have hidx : (⟨grade ℕ v - grade ℕ u, Nat.lt_succ_self _⟩ :
           Fin (grade ℕ v - grade ℕ u + 1)).cast (congrArg (· + 1) hd.symm) =
           ⟨grade ℕ (e v) - grade ℕ (e u), Nat.lt_succ_self _⟩ := Fin.ext hd.symm
       simp [hidx],
     fun i ↦ (apply_covBy_apply_iff e.symm).mpr (c'.2.2.2 (i.cast hd.symm))⟩
  left_inv c := by ext i; simp [mapIntervalMaxChain]
  right_inv c' := by ext i; simp [mapIntervalMaxChain]

/-- Edge labels along `IntervalMaxChain.orderIsoEquiv e c` agree with `lam.comap e` along `c`. -/
theorem IntervalMaxChain.edgeLabel_orderIsoEquiv (e : P ≃o Q) {u v : P}
    (c : IntervalMaxChain P u v) (lam : EdgeLabeling Q)
    (i : Fin (grade ℕ (e v) - grade ℕ (e u))) :
    (IntervalMaxChain.orderIsoEquiv e c).edgeLabel lam i =
      c.edgeLabel (EdgeLabeling.comap e lam) (i.cast (orderIso_grade_sub_grade_map e c.le)) := by
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def, EdgeLabeling.comap_apply]
  rfl

/-- `IntervalMaxChain.orderIsoEquiv` preserves `IsWeaklyInc`. -/
@[simp]
theorem IntervalMaxChain.isWeaklyInc_orderIsoEquiv (e : P ≃o Q) {u v : P}
    (c : IntervalMaxChain P u v) (lam : EdgeLabeling Q) :
    (IntervalMaxChain.orderIsoEquiv e c).IsWeaklyInc lam ↔
      c.IsWeaklyInc (EdgeLabeling.comap e lam) := by
  simp only [IntervalMaxChain.isWeaklyInc_def, Monotone,
    IntervalMaxChain.edgeLabel_orderIsoEquiv]
  have hd : grade ℕ (e v) - grade ℕ (e u) = grade ℕ v - grade ℕ u :=
    orderIso_grade_sub_grade_map e c.le
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ h (by simpa using hab)⟩
  simpa using h (a := a.cast hd.symm) (b := b.cast hd.symm) (by simpa using hab)

/-- `IntervalMaxChain.orderIsoEquiv` preserves `IsStrictlyDec`. -/
@[simp]
theorem IntervalMaxChain.isStrictlyDec_orderIsoEquiv (e : P ≃o Q) {u v : P}
    (c : IntervalMaxChain P u v) (lam : EdgeLabeling Q) :
    (IntervalMaxChain.orderIsoEquiv e c).IsStrictlyDec lam ↔
      c.IsStrictlyDec (EdgeLabeling.comap e lam) := by
  simp only [IntervalMaxChain.isStrictlyDec_def, StrictAnti,
    IntervalMaxChain.edgeLabel_orderIsoEquiv]
  have hd : grade ℕ (e v) - grade ℕ (e u) = grade ℕ v - grade ℕ u :=
    orderIso_grade_sub_grade_map e c.le
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ h (by simpa using hab)⟩
  simpa using h (a := a.cast hd.symm) (b := b.cast hd.symm) (by simpa using hab)

private theorem isRLabeling_comap_of_isRLabeling (e : P ≃o Q) (lam : EdgeLabeling Q)
    (h : IsRLabeling Q lam) : IsRLabeling P (EdgeLabeling.comap e lam) := by
  intro u v huv
  obtain ⟨c', hc', huniq⟩ := h (e.monotone huv)
  let eqv := IntervalMaxChain.orderIsoEquiv e (u := u) (v := v)
  refine ⟨eqv.symm c', ?_, fun c hc ↦ ?_⟩
  · have hc'' : (eqv (eqv.symm c')).IsWeaklyInc lam := by simpa [eqv] using hc'
    exact (IntervalMaxChain.isWeaklyInc_orderIsoEquiv e (eqv.symm c') lam).mp hc''
  · have heq : eqv c = c' :=
      huniq (eqv c) ((IntervalMaxChain.isWeaklyInc_orderIsoEquiv e c lam).mpr hc)
    simpa [eqv] using congrArg eqv.symm heq

/-- `IsRLabeling` is preserved under pullback along an order isomorphism. -/
theorem isRLabeling_comap_iff (e : P ≃o Q) (lam : EdgeLabeling Q) :
    IsRLabeling P (EdgeLabeling.comap e lam) ↔ IsRLabeling Q lam := by
  refine ⟨fun h ↦ ?_, isRLabeling_comap_of_isRLabeling e lam⟩
  have h' := isRLabeling_comap_of_isRLabeling e.symm (EdgeLabeling.comap e lam) h
  rwa [EdgeLabeling.comap_symm_comap] at h'

/-- `IsPosRLabeling` is preserved under pullback along an order isomorphism. -/
theorem isPosRLabeling_comap_iff (e : P ≃o Q) (lam : EdgeLabeling Q) :
    IsPosRLabeling P (EdgeLabeling.comap e lam) ↔ IsPosRLabeling Q lam := by
  refine and_congr (isRLabeling_comap_iff e lam) ⟨fun h u' v' hcov ↦ ?_, fun h u v hcov ↦ ?_⟩
  · have hpos := h ((apply_covBy_apply_iff e.symm).mpr hcov)
    rw [EdgeLabeling.comap_apply] at hpos
    have heq := edgeLabel_eq_of_eq lam (e.apply_symm_apply u') (e.apply_symm_apply v')
      ((apply_covBy_apply_iff e).mpr ((apply_covBy_apply_iff e.symm).mpr hcov)) hcov
    exact heq ▸ hpos
  · rw [EdgeLabeling.comap_apply]
    exact h ((apply_covBy_apply_iff e).mpr hcov)

/-- Order-isomorphism induced equivalence `MaxChain P ≃ MaxChain Q` for bounded graded posets. -/
def MaxChain.orderIsoEquiv [BoundedOrder P] [BoundedOrder Q] (e : P ≃o Q) :
    MaxChain P ≃ MaxChain Q where
  toFun F :=
    let hd : grade ℕ (⊤ : Q) - grade ℕ (⊥ : Q) = grade ℕ (⊤ : P) - grade ℕ (⊥ : P) :=
      orderIso_totalRank_map e
    ⟨fun i ↦ e (F.1 (i.cast (congrArg (· + 1) hd))),
     by simp [Fin.cast, Fin.zero_eta, e.map_bot],
     by
       have hidx : (⟨grade ℕ (⊤ : Q) - grade ℕ (⊥ : Q), Nat.lt_succ_self _⟩ :
           Fin (grade ℕ (⊤ : Q) - grade ℕ (⊥ : Q) + 1)).cast (congrArg (· + 1) hd) =
           ⟨grade ℕ (⊤ : P) - grade ℕ (⊥ : P), Nat.lt_succ_self _⟩ := Fin.ext hd
       exact (congrArg (fun k ↦ e (F.1 k)) hidx).trans (by simp [F.apply_last, e.map_top]),
     fun i ↦ (apply_covBy_apply_iff e).mpr (F.2.2.2 (i.cast hd))⟩
  invFun G :=
    let hd : grade ℕ (⊤ : Q) - grade ℕ (⊥ : Q) = grade ℕ (⊤ : P) - grade ℕ (⊥ : P) :=
      orderIso_totalRank_map e
    ⟨fun i ↦ e.symm (G.1 (i.cast (congrArg (· + 1) hd.symm))),
     by simp [Fin.cast, Fin.zero_eta, e.symm.map_bot],
     by
       have hidx : (⟨grade ℕ (⊤ : P) - grade ℕ (⊥ : P), Nat.lt_succ_self _⟩ :
           Fin (grade ℕ (⊤ : P) - grade ℕ (⊥ : P) + 1)).cast (congrArg (· + 1) hd.symm) =
           ⟨grade ℕ (⊤ : Q) - grade ℕ (⊥ : Q), Nat.lt_succ_self _⟩ := Fin.ext hd.symm
       exact (congrArg (fun k ↦ e.symm (G.1 k)) hidx).trans
         (by simp [G.apply_last, e.symm.map_top]),
     fun i ↦ (apply_covBy_apply_iff e.symm).mpr (G.2.2.2 (i.cast hd.symm))⟩
  left_inv F := IntervalMaxChain.ext (funext fun i ↦ by
    change e.symm (e (F.1 _)) = F.1 i
    rw [e.symm_apply_apply]
    exact congrArg F.1 (Fin.ext rfl))
  right_inv G := IntervalMaxChain.ext (funext fun i ↦ by
    change e (e.symm (G.1 _)) = G.1 i
    rw [e.apply_symm_apply]
    exact congrArg G.1 (Fin.ext rfl))

/-- Edge labels along `MaxChain.orderIsoEquiv e F` agree with `lam.comap e` along `F`. -/
theorem MaxChain.edgeLabel_orderIsoEquiv [BoundedOrder P] [BoundedOrder Q] (e : P ≃o Q)
    (F : MaxChain P) (lam : EdgeLabeling Q) (i : Fin (totalRank Q)) :
    (MaxChain.orderIsoEquiv e F).edgeLabel lam i =
      F.edgeLabel (EdgeLabeling.comap e lam) (i.cast (orderIso_totalRank_map e)) := by
  let j : Fin (grade ℕ (⊤ : Q) - grade ℕ (⊥ : Q)) := i
  change (MaxChain.orderIsoEquiv e F).edgeLabel lam j =
    F.edgeLabel (EdgeLabeling.comap e lam) (j.cast (orderIso_totalRank_map e))
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def, EdgeLabeling.comap_apply]
  rfl

/-- `MaxChain.orderIsoEquiv` preserves `desSet` (with pulled-back edge labeling). -/
@[simp]
theorem MaxChain.desSet_orderIsoEquiv [BoundedOrder P] [BoundedOrder Q] (e : P ≃o Q)
    (F : MaxChain P) (lam : EdgeLabeling Q) :
    (MaxChain.orderIsoEquiv e F).desSet lam = F.desSet (EdgeLabeling.comap e lam) := by
  have hd : totalRank Q = totalRank P := orderIso_totalRank_map e
  ext k
  simp only [MaxChain.mem_desSet_iff]
  constructor
  · rintro ⟨hk1, hk2, hlt⟩
    have hk2P : k < totalRank P := hd ▸ hk2
    have h1 := MaxChain.edgeLabel_orderIsoEquiv e F lam ⟨k, hk2⟩
    have h2 := MaxChain.edgeLabel_orderIsoEquiv e F lam
      ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk2⟩
    refine ⟨hk1, hk2P, ?_⟩
    exact (lt_of_eq_of_lt h1.symm (lt_of_lt_of_eq hlt h2))
  · rintro ⟨hk1, hk2, hlt⟩
    have hk2Q : k < totalRank Q := hd.symm ▸ hk2
    have h1 := MaxChain.edgeLabel_orderIsoEquiv e F lam ⟨k, hk2Q⟩
    have h2 := MaxChain.edgeLabel_orderIsoEquiv e F lam
      ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk2Q⟩
    refine ⟨hk1, hk2Q, ?_⟩
    exact (lt_of_eq_of_lt h1 (lt_of_lt_of_eq hlt h2.symm))

/-- `MaxChain.orderIsoEquiv` preserves `des` (with pulled-back edge labeling). -/
@[simp]
theorem MaxChain.des_orderIsoEquiv [BoundedOrder P] [BoundedOrder Q] (e : P ≃o Q)
    (F : MaxChain P) (lam : EdgeLabeling Q) :
    (MaxChain.orderIsoEquiv e F).des lam = F.des (EdgeLabeling.comap e lam) := by
  rw [MaxChain.des_def, MaxChain.des_def, MaxChain.desSet_orderIsoEquiv]

end OrderIsoTransport

end Papers.arxiv_2406_18932
