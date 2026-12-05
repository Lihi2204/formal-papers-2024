module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02407.KnillLaflamme

/-!
# Symmetric-Basis Support, Distance, and Matrix-Element Toolkit

Reusable `l1Dist`, `stepWeight`, finite-sum `symUnitVec`, and `mkCodeFromZero` matrix-element
lemmas supporting sparsity, double permutation invariance, concrete code constructions, and
counterexamples under standard Lean axioms.

## Main declarations

- `l1Dist_comm`, `l1Dist_self`, `l1Dist_eq_zero_iff`, `l1Dist_triangle`,
  `l1Dist_shiftWeight`, `l1Dist_shiftWeight_left`, `l1Dist_stepWeight`.
- `stepWeight_ne_self`, `stepWeight_ne_swap`, `stepWeight_eq_stepWeight_iff`.
- `inner_symUnitVec_flipOp_symUnitVec`, `inner_symUnitVec_flipOp_eq_zero_of_ne`,
  `inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt`, `inner_flipOp_flipOp_symUnitVec_ne_pair`,
  `inner_opS_opS_symUnitVec_self`, `inner_opA_opA_symUnitVec_self`,
  `inner_opS_opA_symUnitVec_self`, `inner_opA_opS_symUnitVec_self`,
  `inner_opD_opD_symUnitVec`, `inner_flipOp_opD_symUnitVec_eq_zero_of_ne`.
- `norm_sum_symUnitVec_sq`, `opZ_sum_symUnitVec_eq_self`, `symBasis_repr_sum_symUnitVec`,
  `mem_symSupport_sum_symUnitVec_iff`, `mkCodeFromZero_logicalKet_sum`,
  `mem_symSupport_mkCodeFromZero_iff`, `inner_mkCodeFromZero_opD_sum`,
  `inner_opD_opD_mkCodeFromZero_sum`, `inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist`.

## Source correspondence

- Supporting machinery for `ms.tex:331–550` and `supplement.tex:384–685`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Section 1: `l1Dist` metric properties and `stepWeight` separation -/

/-- Symmetry of the `ℓ¹` distance on weight vectors. -/
theorem l1Dist_comm {d N : ℕ} [NeZero d] (u v : WeightVec d N) :
    l1Dist u v = l1Dist v u := by
  simp only [l1Dist_def]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- Zero self-distance for `l1Dist`. -/
@[simp]
theorem l1Dist_self {d N : ℕ} [NeZero d] (u : WeightVec d N) : l1Dist u u = 0 := by
  simp [l1Dist_def]

/-- `l1Dist u v = 0` iff `u = v`. -/
theorem l1Dist_eq_zero_iff {d N : ℕ} [NeZero d] (u v : WeightVec d N) :
    l1Dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    rw [l1Dist_def, Finset.sum_eq_zero_iff] at h
    ext ξ
    have hξ := Int.natAbs_eq_zero.mp (h ξ (Finset.mem_univ ξ))
    omega
  · rintro rfl
    exact l1Dist_self u

/-- Triangle inequality for `l1Dist` on weight vectors. -/
theorem l1Dist_triangle {d N : ℕ} [NeZero d] (u v w : WeightVec d N) :
    l1Dist u w ≤ l1Dist u v + l1Dist v w := by
  simp only [l1Dist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have heq : (u.1 ξ : ℤ) - (w.1 ξ : ℤ) =
      ((u.1 ξ : ℤ) - (v.1 ξ : ℤ)) + ((v.1 ξ : ℤ) - (w.1 ξ : ℤ)) := by ring
  rw [heq]
  exact Int.natAbs_add_le _ _

/-- Cyclic shifts are isometries for `l1Dist`. -/
theorem l1Dist_shiftWeight {d N : ℕ} [NeZero d] (u v : WeightVec d N) (δ : ZMod d) :
    l1Dist (shiftWeight u δ) (shiftWeight v δ) = l1Dist u v := by
  simp only [l1Dist_def, shiftWeight_apply]
  exact Fintype.sum_equiv (Equiv.subRight δ) _ _ fun _ => rfl

/-- Shifting the left argument in `l1Dist` shifts the right argument by `-δ`. -/
theorem l1Dist_shiftWeight_left {d N : ℕ} [NeZero d] (u v : WeightVec d N) (δ : ZMod d) :
    l1Dist (shiftWeight u δ) v = l1Dist u (shiftWeight v (-δ)) := by
  calc
    l1Dist (shiftWeight u δ) v
        = l1Dist (shiftWeight (shiftWeight u δ) (-δ)) (shiftWeight v (-δ)) :=
          (l1Dist_shiftWeight _ _ (-δ)).symm
    _ = l1Dist u (shiftWeight v (-δ)) := by
          rw [shiftWeight_shiftWeight, add_neg_cancel, shiftWeight_zero]

/-- Shifting both arguments of `l1Dist` independently reduces to a relative shift. -/
theorem l1Dist_shiftWeight_both {d N : ℕ} [NeZero d] (u v : WeightVec d N) (a b : ZMod d) :
    l1Dist (shiftWeight u a) (shiftWeight v b) = l1Dist u (shiftWeight v (b - a)) := by
  rw [l1Dist_shiftWeight_left, shiftWeight_shiftWeight, ← sub_eq_add_neg]

/-- Single step `stepWeight u p q hpq hq` differs from `u`. -/
theorem stepWeight_ne_self {d N : ℕ} [NeZero d] (u : WeightVec d N) {p q : ZMod d}
    (hpq : p ≠ q) (hq : 0 < u.1 q) : stepWeight u p q hpq hq ≠ u := by
  intro h
  have hp := congrArg (fun w : WeightVec d N => w.1 p) h
  simp only [stepWeight_apply, ↓reduceIte] at hp
  omega

/-- Oppositely oriented single steps from the same vector are distinct. -/
theorem stepWeight_ne_swap {d N : ℕ} [NeZero d] (u : WeightVec d N) {p q : ZMod d}
    (hpq : p ≠ q) (hq : 0 < u.1 q) (hp : 0 < u.1 p) :
    stepWeight u p q hpq hq ≠ stepWeight u q p hpq.symm hp := by
  intro h
  have hcoord := congrArg (fun w : WeightVec d N => w.1 p) h
  simp only [stepWeight_apply, ↓reduceIte, hpq] at hcoord
  omega

/-- Injectivity of `stepWeight` in the index pair `(p, q)` from a fixed `u`. -/
theorem stepWeight_eq_stepWeight_iff {d N : ℕ} [NeZero d] (u : WeightVec d N)
    {p q r s : ZMod d} (hpq : p ≠ q) (hq : 0 < u.1 q) (hrs : r ≠ s) (hs : 0 < u.1 s) :
    stepWeight u p q hpq hq = stepWeight u r s hrs hs ↔ p = r ∧ q = s := by
  constructor
  · intro h
    have hp : (stepWeight u p q hpq hq).1 p = (stepWeight u r s hrs hs).1 p :=
      congrArg (fun w : WeightVec d N => w.1 p) h
    have hq' : (stepWeight u p q hpq hq).1 q = (stepWeight u r s hrs hs).1 q :=
      congrArg (fun w : WeightVec d N => w.1 q) h
    simp only [stepWeight_apply, ↓reduceIte] at hp hq'
    have hpr : p = r := by
      by_cases h1 : p = r
      · exact h1
      · by_cases h2 : p = s
        · subst h2; simp only [h1, ↓reduceIte] at hp; omega
        · simp only [h1, h2, ↓reduceIte] at hp; omega
    have hqs : q = s := by
      by_cases h1 : q = s
      · exact h1
      · by_cases h2 : q = r
        · subst h2; simp only [hpq.symm, ↓reduceIte] at hq'; omega
        · simp only [hpq.symm, h1, h2, ↓reduceIte] at hq'; omega
    exact ⟨hpr, hqs⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Exact `ℓ¹` distance from `u` to `stepWeight u p q hpq hq` is `2`. -/
theorem l1Dist_stepWeight {d N : ℕ} [NeZero d] (u : WeightVec d N) {p q : ZMod d}
    (hpq : p ≠ q) (hq : 0 < u.1 q) : l1Dist u (stepWeight u p q hpq hq) = 2 := by
  rw [l1Dist_def]
  have hqp : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hqp]
  have hrest :
      ∑ ξ ∈ (Finset.univ.erase p).erase q,
        Int.natAbs ((u.1 ξ : ℤ) - ((stepWeight u p q hpq hq).1 ξ : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun ξ hξ => ?_
    have hξq : ξ ≠ q := (Finset.mem_erase.mp hξ).1
    have hξp : ξ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hξ).2).1
    simp [stepWeight_apply, hξp, hξq]
  rw [hrest, add_zero]
  simp only [stepWeight_apply, ↓reduceIte, hpq.symm]
  have hp_term : Int.natAbs ((u.1 p : ℤ) - ((u.1 p + 1 : ℕ) : ℤ)) = 1 := by
    have : (u.1 p : ℤ) - ((u.1 p + 1 : ℕ) : ℤ) = -1 := by push_cast; ring
    rw [this]; rfl
  have hq_term : Int.natAbs ((u.1 q : ℤ) - ((u.1 q - 1 : ℕ) : ℤ)) = 1 := by
    have hle : 1 ≤ u.1 q := hq
    have : (u.1 q : ℤ) - ((u.1 q - 1 : ℕ) : ℤ) = 1 := by omega
    rw [this]; rfl
  rw [hp_term, hq_term]

/-! ### Section 2: `symUnitVec` inner products with `flipOp` and `opD` -/

private theorem inner_symUnitVec_ite {d N : ℕ} [NeZero d] (u : WeightVec d N)
    (P : Prop) [Decidable P] (c : P → ℂ) (w : P → WeightVec d N) :
    ⟪symUnitVec u, if h : P then c h • symUnitVec (w h) else 0⟫_ℂ =
      if h : P then (if u = w h then c h else 0) else 0 := by
  by_cases h : P
  · simp only [h, ↓reduceDIte, inner_smul_right, inner_symUnitVec, mul_ite, mul_one, mul_zero]
  · simp only [h, ↓reduceDIte, inner_zero_right]

private theorem inner_ite_symUnitVec {d N : ℕ} [NeZero d] (v : WeightVec d N)
    (P : Prop) [Decidable P] (c : P → ℂ) (w : P → WeightVec d N) :
    ⟪if h : P then c h • symUnitVec (w h) else 0, symUnitVec v⟫_ℂ =
      if h : P then (if w h = v then star (c h) else 0) else 0 := by
  by_cases h : P
  · simp only [h, ↓reduceDIte, inner_smul_left, Complex.star_def, inner_symUnitVec, mul_ite,
      mul_one, mul_zero]
  · simp only [h, ↓reduceDIte, inner_zero_left]

private theorem inner_ite_ite_symUnitVec {d N : ℕ} [NeZero d]
    (P Q : Prop) [Decidable P] [Decidable Q]
    (c : P → ℂ) (w₁ : P → WeightVec d N) (e : Q → ℂ) (w₂ : Q → WeightVec d N) :
    ⟪if h : P then c h • symUnitVec (w₁ h) else 0,
      if k : Q then e k • symUnitVec (w₂ k) else 0⟫_ℂ =
      if h : P then
        (if k : Q then (if w₁ h = w₂ k then star (c h) * e k else 0) else 0)
      else 0 := by
  by_cases h : P <;> by_cases k : Q
  · simp only [h, k, ↓reduceDIte, inner_smul_left, inner_smul_right, Complex.star_def,
      inner_symUnitVec, mul_ite, mul_one, mul_zero]
    by_cases heq : w₁ h = w₂ k
    · simp only [heq, ↓reduceIte, mul_comm]
    · simp only [heq, ↓reduceIte]
  · simp only [h, k, ↓reduceDIte, inner_zero_right]
  · simp only [h, k, ↓reduceDIte, inner_zero_left]
  · simp only [h, k, ↓reduceDIte, inner_zero_left]

private theorem inner_ite_ite_symUnitVec_self {d N : ℕ} [NeZero d]
    (P : Prop) [Decidable P] (c e : P → ℂ) (w : P → WeightVec d N) :
    ⟪if h : P then c h • symUnitVec (w h) else 0,
      if h : P then e h • symUnitVec (w h) else 0⟫_ℂ =
      if h : P then star (c h) * e h else 0 := by
  by_cases h : P
  · simp only [h, ↓reduceDIte, inner_smul_left, inner_smul_right, Complex.star_def,
      inner_symUnitVec, ↓reduceIte, one_mul, mul_comm]
  · simp only [h, ↓reduceDIte, inner_zero_left]

/-- Exact inner product `⟨u | flipOp Γ p q | v⟩` between normalized symmetric basis states. -/
theorem inner_symUnitVec_flipOp_symUnitVec {d N : ℕ} [NeZero d] (Γ : FlipKind)
    {p q : ZMod d} (hpq : p ≠ q) (u v : WeightVec d N) :
    ⟪symUnitVec u, flipOp Γ p q (symUnitVec v)⟫_ℂ =
      match Γ with
      | .sym =>
          (if hq : 0 < v.1 q then
            if u = stepWeight v p q hpq hq then
              (Real.sqrt (((v.1 p + 1) * v.1 q : ℕ) : ℝ) : ℂ) else 0 else 0) +
          (if hp : 0 < v.1 p then
            if u = stepWeight v q p hpq.symm hp then
              (Real.sqrt (((v.1 q + 1) * v.1 p : ℕ) : ℝ) : ℂ) else 0 else 0)
      | .antisym =>
          (if hq : 0 < v.1 q then
            if u = stepWeight v p q hpq hq then
              -Complex.I * (Real.sqrt (((v.1 p + 1) * v.1 q : ℕ) : ℝ) : ℂ) else 0 else 0) +
          (if hp : 0 < v.1 p then
            if u = stepWeight v q p hpq.symm hp then
              Complex.I * (Real.sqrt (((v.1 q + 1) * v.1 p : ℕ) : ℝ) : ℂ) else 0 else 0) := by
  cases Γ with
  | sym =>
    simp only [flipOp_sym, opS_symUnitVec hpq, inner_add_right]
    rw [inner_symUnitVec_ite, inner_symUnitVec_ite]
  | antisym =>
    simp only [flipOp_antisym, opA_symUnitVec hpq, inner_add_right]
    rw [inner_symUnitVec_ite, inner_symUnitVec_ite]

/-- Vanishing of `⟨u | flipOp Γ p q | v⟩` whenever `l1Dist u v ≠ 2`. -/
theorem inner_symUnitVec_flipOp_eq_zero_of_ne {d N : ℕ} [NeZero d] (Γ : FlipKind)
    {p q : ZMod d} (hpq : p ≠ q) {u v : WeightVec d N} (hdist : l1Dist u v ≠ 2) :
    ⟪symUnitVec u, flipOp Γ p q (symUnitVec v)⟫_ℂ = 0 := by
  rw [inner_symUnitVec_flipOp_symUnitVec Γ hpq]
  have h1 : ∀ (hq : 0 < v.1 q), u ≠ stepWeight v p q hpq hq := fun hq heq =>
    hdist (heq ▸ (l1Dist_comm (stepWeight v p q hpq hq) v ▸ l1Dist_stepWeight v hpq hq))
  have h2 : ∀ (hp : 0 < v.1 p), u ≠ stepWeight v q p hpq.symm hp := fun hp heq =>
    hdist (heq ▸ (l1Dist_comm (stepWeight v q p hpq.symm hp) v ▸
      l1Dist_stepWeight v hpq.symm hp))
  cases Γ with
  | sym =>
    simp only
    split_ifs with hq hu1 hp hu2 <;> simp_all
  | antisym =>
    simp only
    split_ifs with hq hu1 hp hu2 <;> simp_all

/-- Exact diagonal inner product `⟨u | D̃^{(ℓ)} | v⟩`. -/
theorem inner_symUnitVec_opD_symUnitVec {d N : ℕ} [NeZero d] (l : ZMod d)
    (u v : WeightVec d N) :
    ⟪symUnitVec u, opD l (symUnitVec v)⟫_ℂ =
      if u = v then (v.1 l : ℂ) - (v.1 (l + 1) : ℂ) else 0 := by
  rw [opD_symUnitVec, inner_smul_right, inner_symUnitVec]
  split_ifs <;> simp

/-- Exact quadratic `D̃` inner product `⟨D̃^{(p)} |u⟩, D̃^{(q)} |v⟩⟩`. -/
theorem inner_opD_opD_symUnitVec {d N : ℕ} [NeZero d] (p q : ZMod d) (u v : WeightVec d N) :
    ⟪opD p (symUnitVec u), opD q (symUnitVec v)⟫_ℂ =
      if u = v then
        ((u.1 p : ℂ) - (u.1 (p + 1) : ℂ)) * ((v.1 q : ℂ) - (v.1 (q + 1) : ℂ))
      else 0 := by
  rw [opD_symUnitVec, opD_symUnitVec, inner_smul_left, inner_smul_right, inner_symUnitVec]
  have hconj : starRingEnd ℂ ((u.1 p : ℂ) - (u.1 (p + 1) : ℂ)) =
      (u.1 p : ℂ) - (u.1 (p + 1) : ℂ) := by
    simp
  rw [hconj]
  split_ifs <;> ring

/-- Vanishing of `⟨flipOp Γ p q |u⟩, opD l |v⟩⟩` whenever `l1Dist u v ≠ 2`. -/
theorem inner_flipOp_opD_symUnitVec_eq_zero_of_ne {d N : ℕ} [NeZero d] (Γ : FlipKind)
    {p q : ZMod d} (hpq : p ≠ q) (l : ZMod d) {u v : WeightVec d N}
    (hdist : l1Dist u v ≠ 2) :
    ⟪flipOp Γ p q (symUnitVec u), opD l (symUnitVec v)⟫_ℂ = 0 := by
  rw [opD_symUnitVec, inner_smul_right, ← inner_conj_symm]
  have h0 := inner_symUnitVec_flipOp_eq_zero_of_ne Γ hpq (u := v) (v := u)
    (by rwa [l1Dist_comm])
  simp [h0]

/-- Vanishing of `⟨flipOp Γ p q |u⟩, flipOp Υ r s |v⟩⟩` whenever `4 < l1Dist u v`. -/
theorem inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt {d N : ℕ} [NeZero d] (Γ Υ : FlipKind)
    {p q r s : ZMod d} (hpq : p ≠ q) (hrs : r ≠ s) {u v : WeightVec d N}
    (hdist : 4 < l1Dist u v) :
    ⟪flipOp Γ p q (symUnitVec u), flipOp Υ r s (symUnitVec v)⟫_ℂ = 0 := by
  have hne : ∀ {w₁ w₂ : WeightVec d N},
      l1Dist u w₁ = 2 → l1Dist v w₂ = 2 → w₁ ≠ w₂ := by
    intro w₁ w₂ hw₁ hw₂ heq
    have htri := le_trans (l1Dist_triangle u w₁ v) (Nat.add_le_add_left
      (by rw [heq, l1Dist_comm, hw₂]) _)
    rw [hw₁] at htri
    omega
  have hadd : ∀ x y z w : symSpace d N,
      ⟪x + y, z + w⟫_ℂ = ⟪x, z⟫_ℂ + ⟪x, w⟫_ℂ + ⟪y, z⟫_ℂ + ⟪y, w⟫_ℂ := fun x y z w => by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  have h4 : ∀ (P Q : Prop) [Decidable P] [Decidable Q]
      (c : P → ℂ) (w₁ : P → WeightVec d N) (e : Q → ℂ) (w₂ : Q → WeightVec d N),
      (∀ hp, l1Dist u (w₁ hp) = 2) → (∀ hq, l1Dist v (w₂ hq) = 2) →
      ⟪if h : P then c h • symUnitVec (w₁ h) else 0,
        if k : Q then e k • symUnitVec (w₂ k) else 0⟫_ℂ = 0 := by
    intro P Q _ _ c w₁ e w₂ hw₁ hw₂
    rw [inner_ite_ite_symUnitVec]
    split_ifs with h k hwe
    · exact absurd hwe (hne (hw₁ h) (hw₂ k))
    · rfl
    · rfl
    · rfl
  cases Γ with
  | sym =>
    cases Υ with
    | sym =>
      simp only [flipOp_sym, opS_symUnitVec hpq, opS_symUnitVec hrs]
      rw [hadd]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq h)
        (fun h => l1Dist_stepWeight v hrs h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq h)
        (fun h => l1Dist_stepWeight v hrs.symm h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq.symm h)
        (fun h => l1Dist_stepWeight v hrs h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq.symm h)
        (fun h => l1Dist_stepWeight v hrs.symm h)]
      ring
    | antisym =>
      simp only [flipOp_sym, flipOp_antisym, opS_symUnitVec hpq, opA_symUnitVec hrs]
      rw [hadd]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq h)
        (fun h => l1Dist_stepWeight v hrs h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq h)
        (fun h => l1Dist_stepWeight v hrs.symm h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq.symm h)
        (fun h => l1Dist_stepWeight v hrs h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq.symm h)
        (fun h => l1Dist_stepWeight v hrs.symm h)]
      ring
  | antisym =>
    cases Υ with
    | sym =>
      simp only [flipOp_sym, flipOp_antisym, opA_symUnitVec hpq, opS_symUnitVec hrs]
      rw [hadd]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq h)
        (fun h => l1Dist_stepWeight v hrs h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq h)
        (fun h => l1Dist_stepWeight v hrs.symm h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq.symm h)
        (fun h => l1Dist_stepWeight v hrs h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq.symm h)
        (fun h => l1Dist_stepWeight v hrs.symm h)]
      ring
    | antisym =>
      simp only [flipOp_antisym, opA_symUnitVec hpq, opA_symUnitVec hrs]
      rw [hadd]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq h)
        (fun h => l1Dist_stepWeight v hrs h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq h)
        (fun h => l1Dist_stepWeight v hrs.symm h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq.symm h)
        (fun h => l1Dist_stepWeight v hrs h)]
      rw [h4 _ _ _ _ _ _ (fun h => l1Dist_stepWeight u hpq.symm h)
        (fun h => l1Dist_stepWeight v hrs.symm h)]
      ring

private theorem zmod_cast_pair_ne {d p q r s : ℕ} (hpq : p < q) (hq : q < d)
    (hrs : r < s) (hs : s < d) (hne : (p, q) ≠ (r, s)) :
    ¬ ((p : ZMod d) = (r : ZMod d) ∧ (q : ZMod d) = (s : ZMod d)) ∧
    ¬ ((p : ZMod d) = (s : ZMod d) ∧ (q : ZMod d) = (r : ZMod d)) := by
  have hcast : ∀ {a b : ℕ}, a < d → b < d → (a : ZMod d) = (b : ZMod d) → a = b := by
    intro a b ha hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    exact hne (Prod.ext (hcast (lt_trans hpq hq) (lt_trans hrs hs) h1) (hcast hq hs h2))
  · rintro ⟨h1, h2⟩
    have hps := hcast (lt_trans hpq hq) hs h1
    have hqr := hcast hq (lt_trans hrs hs) h2
    omega

/-- Orthogonality of `flipOp Γ (p,q) |u⟩` and `flipOp Υ (r,s) |u⟩` when `(p,q) ≠ (r,s)`. -/
theorem inner_flipOp_flipOp_symUnitVec_ne_pair {d N : ℕ} [NeZero d] (Γ Υ : FlipKind)
    {p q r s : ℕ} (hpq : p < q) (hq : q < d) (hrs : r < s) (hs : s < d)
    (hne : (p, q) ≠ (r, s)) (u : WeightVec d N) :
    ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (symUnitVec u),
      flipOp Υ (r : ZMod d) (s : ZMod d) (symUnitVec u)⟫_ℂ = 0 := by
  have hpqZ : (p : ZMod d) ≠ (q : ZMod d) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (lt_trans hpq hq), ZMod.val_natCast_of_lt hq] at hv
    omega
  have hrsZ : (r : ZMod d) ≠ (s : ZMod d) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (lt_trans hrs hs), ZMod.val_natCast_of_lt hs] at hv
    omega
  obtain ⟨hne1, hne2⟩ := zmod_cast_pair_ne hpq hq hrs hs hne
  have hstep_ne : ∀ {a b c e : ZMod d} (hab : a ≠ b) (hce : c ≠ e)
      (hb : 0 < u.1 b) (he : 0 < u.1 e), ¬ (a = c ∧ b = e) →
      stepWeight u a b hab hb ≠ stepWeight u c e hce he := fun hab hce hb he hne' heq =>
    hne' ((stepWeight_eq_stepWeight_iff u hab hb hce he).mp heq)
  have h4 : ∀ (P Q : Prop) [Decidable P] [Decidable Q]
      (c : P → ℂ) (w₁ : P → WeightVec d N) (e : Q → ℂ) (w₂ : Q → WeightVec d N),
      (∀ hp hq, w₁ hp ≠ w₂ hq) →
      ⟪if h : P then c h • symUnitVec (w₁ h) else 0,
        if k : Q then e k • symUnitVec (w₂ k) else 0⟫_ℂ = 0 := by
    intro P Q _ _ c w₁ e w₂ hw
    rw [inner_ite_ite_symUnitVec]
    split_ifs with h k hwe
    · exact absurd hwe (hw h k)
    · rfl
    · rfl
    · rfl
  have hadd : ∀ x y z w : symSpace d N,
      ⟪x + y, z + w⟫_ℂ = ⟪x, z⟫_ℂ + ⟪x, w⟫_ℂ + ⟪y, z⟫_ℂ + ⟪y, w⟫_ℂ := fun x y z w => by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  have hne1' : ¬ ((q : ZMod d) = (s : ZMod d) ∧ (p : ZMod d) = (r : ZMod d)) :=
    fun ⟨a, b⟩ => hne1 ⟨b, a⟩
  have hne2' : ¬ ((q : ZMod d) = (r : ZMod d) ∧ (p : ZMod d) = (s : ZMod d)) :=
    fun ⟨a, b⟩ => hne2 ⟨b, a⟩
  cases Γ <;> cases Υ
  · simp only [flipOp_sym, opS_symUnitVec hpqZ, opS_symUnitVec hrsZ]
    rw [hadd, h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ hrsZ h k hne1),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ hrsZ.symm h k hne2),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ.symm hrsZ h k hne2'),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ.symm hrsZ.symm h k hne1')]
    ring
  · simp only [flipOp_sym, flipOp_antisym, opS_symUnitVec hpqZ, opA_symUnitVec hrsZ]
    rw [hadd, h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ hrsZ h k hne1),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ hrsZ.symm h k hne2),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ.symm hrsZ h k hne2'),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ.symm hrsZ.symm h k hne1')]
    ring
  · simp only [flipOp_sym, flipOp_antisym, opA_symUnitVec hpqZ, opS_symUnitVec hrsZ]
    rw [hadd, h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ hrsZ h k hne1),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ hrsZ.symm h k hne2),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ.symm hrsZ h k hne2'),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ.symm hrsZ.symm h k hne1')]
    ring
  · simp only [flipOp_antisym, opA_symUnitVec hpqZ, opA_symUnitVec hrsZ]
    rw [hadd, h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ hrsZ h k hne1),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ hrsZ.symm h k hne2),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ.symm hrsZ h k hne2'),
      h4 _ _ _ _ _ _ (fun h k => hstep_ne hpqZ.symm hrsZ.symm h k hne1')]
    ring

private theorem sqrt_mul_self_cast (n : ℕ) :
    (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)

private theorem inner_ite_ite_ne_zero {d N : ℕ} [NeZero d]
    (P Q : Prop) [Decidable P] [Decidable Q]
    (c : P → ℂ) (w₁ : P → WeightVec d N) (e : Q → ℂ) (w₂ : Q → WeightVec d N)
    (hne : ∀ hp hq, w₁ hp ≠ w₂ hq) :
    ⟪if h : P then c h • symUnitVec (w₁ h) else 0,
      if k : Q then e k • symUnitVec (w₂ k) else 0⟫_ℂ = 0 := by
  rw [inner_ite_ite_symUnitVec]
  split_ifs with h k heq
  · exact absurd heq (hne h k)
  · rfl
  · rfl
  · rfl

/-- Diagonal inner product `⟨S̃^{(p,q)} |u⟩, S̃^{(p,q)} |u⟩⟩ = (u_p+1)u_q + (u_q+1)u_p`. -/
theorem inner_opS_opS_symUnitVec_self {d N : ℕ} [NeZero d] {p q : ZMod d} (hpq : p ≠ q)
    (u : WeightVec d N) :
    ⟪opS p q (symUnitVec u), opS p q (symUnitVec u)⟫_ℂ =
      (((u.1 p + 1) * u.1 q + (u.1 q + 1) * u.1 p : ℕ) : ℂ) := by
  rw [opS_symUnitVec hpq]
  have hswap := stepWeight_ne_swap u hpq
  have hadd : ∀ x y : symSpace d N,
      ⟪x + y, x + y⟫_ℂ = ⟪x, x⟫_ℂ + ⟪x, y⟫_ℂ + ⟪y, x⟫_ℂ + ⟪y, y⟫_ℂ := fun x y => by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  rw [hadd, inner_ite_ite_ne_zero _ _ _ _ _ _ hswap,
    inner_ite_ite_ne_zero _ _ _ _ _ _ (fun h k => (hswap k h).symm)]
  have hd1 : ⟪if hq : 0 < u.1 q then
        (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ) • symUnitVec (stepWeight u p q hpq hq)
      else 0,
      if hq : 0 < u.1 q then
        (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ) • symUnitVec (stepWeight u p q hpq hq)
      else 0⟫_ℂ = (((u.1 p + 1) * u.1 q : ℕ) : ℂ) := by
    rw [inner_ite_ite_symUnitVec_self]
    split_ifs with hq
    · simp only [Complex.star_def, Complex.conj_ofReal, sqrt_mul_self_cast]
    · simp [Nat.eq_zero_of_not_pos hq]
  have hd2 : ⟪if hp : 0 < u.1 p then
        (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ) •
          symUnitVec (stepWeight u q p hpq.symm hp)
      else 0,
      if hp : 0 < u.1 p then
        (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ) •
          symUnitVec (stepWeight u q p hpq.symm hp)
      else 0⟫_ℂ = (((u.1 q + 1) * u.1 p : ℕ) : ℂ) := by
    rw [inner_ite_ite_symUnitVec_self]
    split_ifs with hp
    · simp only [Complex.star_def, Complex.conj_ofReal, sqrt_mul_self_cast]
    · simp [Nat.eq_zero_of_not_pos hp]
  rw [hd1, hd2]
  push_cast; ring

/-- Diagonal inner product `⟨Ã^{(p,q)} |u⟩, Ã^{(p,q)} |u⟩⟩ = (u_p+1)u_q + (u_q+1)u_p`. -/
theorem inner_opA_opA_symUnitVec_self {d N : ℕ} [NeZero d] {p q : ZMod d} (hpq : p ≠ q)
    (u : WeightVec d N) :
    ⟪opA p q (symUnitVec u), opA p q (symUnitVec u)⟫_ℂ =
      (((u.1 p + 1) * u.1 q + (u.1 q + 1) * u.1 p : ℕ) : ℂ) := by
  rw [opA_symUnitVec hpq]
  have hswap := stepWeight_ne_swap u hpq
  have hadd : ∀ x y : symSpace d N,
      ⟪x + y, x + y⟫_ℂ = ⟪x, x⟫_ℂ + ⟪x, y⟫_ℂ + ⟪y, x⟫_ℂ + ⟪y, y⟫_ℂ := fun x y => by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  rw [hadd, inner_ite_ite_ne_zero _ _ _ _ _ _ hswap,
    inner_ite_ite_ne_zero _ _ _ _ _ _ (fun h k => (hswap k h).symm)]
  have hd1 : ⟪if hq : 0 < u.1 q then
        (-Complex.I * (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ)) •
          symUnitVec (stepWeight u p q hpq hq)
      else 0,
      if hq : 0 < u.1 q then
        (-Complex.I * (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ)) •
          symUnitVec (stepWeight u p q hpq hq)
      else 0⟫_ℂ = (((u.1 p + 1) * u.1 q : ℕ) : ℂ) := by
    rw [inner_ite_ite_symUnitVec_self]
    split_ifs with hq
    · simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        Complex.conj_ofReal]
      have hsq : (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ) *
          (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ) = (((u.1 p + 1) * u.1 q : ℕ) : ℂ) :=
        sqrt_mul_self_cast _
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(((u.1 p + 1) * u.1 q : ℕ) : ℂ) * hi -
        (Complex.I * Complex.I) * hsq
    · simp [Nat.eq_zero_of_not_pos hq]
  have hd2 : ⟪if hp : 0 < u.1 p then
        (Complex.I * (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ)) •
          symUnitVec (stepWeight u q p hpq.symm hp)
      else 0,
      if hp : 0 < u.1 p then
        (Complex.I * (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ)) •
          symUnitVec (stepWeight u q p hpq.symm hp)
      else 0⟫_ℂ = (((u.1 q + 1) * u.1 p : ℕ) : ℂ) := by
    rw [inner_ite_ite_symUnitVec_self]
    split_ifs with hp
    · simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      have hsq : (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ) *
          (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ) = (((u.1 q + 1) * u.1 p : ℕ) : ℂ) :=
        sqrt_mul_self_cast _
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(((u.1 q + 1) * u.1 p : ℕ) : ℂ) * hi -
        (Complex.I * Complex.I) * hsq
    · simp [Nat.eq_zero_of_not_pos hp]
  rw [hd1, hd2]
  push_cast; ring

/-- Diagonal mixed inner product `⟨S̃^{(p,q)} |u⟩, Ã^{(p,q)} |u⟩⟩ = i (u_p - u_q)`. -/
theorem inner_opS_opA_symUnitVec_self {d N : ℕ} [NeZero d] {p q : ZMod d} (hpq : p ≠ q)
    (u : WeightVec d N) :
    ⟪opS p q (symUnitVec u), opA p q (symUnitVec u)⟫_ℂ =
      Complex.I * ((u.1 p : ℂ) - (u.1 q : ℂ)) := by
  rw [opS_symUnitVec hpq, opA_symUnitVec hpq]
  have hswap := stepWeight_ne_swap u hpq
  have hadd : ∀ x y z w : symSpace d N,
      ⟪x + y, z + w⟫_ℂ = ⟪x, z⟫_ℂ + ⟪x, w⟫_ℂ + ⟪y, z⟫_ℂ + ⟪y, w⟫_ℂ := fun x y z w => by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  rw [hadd, inner_ite_ite_ne_zero _ _ _ _ _ _ hswap,
    inner_ite_ite_ne_zero _ _ _ _ _ _ (fun h k => (hswap k h).symm)]
  have hd1 : ⟪if hq : 0 < u.1 q then
        (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ) • symUnitVec (stepWeight u p q hpq hq)
      else 0,
      if hq : 0 < u.1 q then
        (-Complex.I * (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ)) •
          symUnitVec (stepWeight u p q hpq hq)
      else 0⟫_ℂ = -Complex.I * (((u.1 p + 1) * u.1 q : ℕ) : ℂ) := by
    rw [inner_ite_ite_symUnitVec_self]
    split_ifs with hq
    · simp only [Complex.star_def, Complex.conj_ofReal]
      have hsq := sqrt_mul_self_cast ((u.1 p + 1) * u.1 q)
      linear_combination -Complex.I * hsq
    · simp [Nat.eq_zero_of_not_pos hq]
  have hd2 : ⟪if hp : 0 < u.1 p then
        (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ) •
          symUnitVec (stepWeight u q p hpq.symm hp)
      else 0,
      if hp : 0 < u.1 p then
        (Complex.I * (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ)) •
          symUnitVec (stepWeight u q p hpq.symm hp)
      else 0⟫_ℂ = Complex.I * (((u.1 q + 1) * u.1 p : ℕ) : ℂ) := by
    rw [inner_ite_ite_symUnitVec_self]
    split_ifs with hp
    · simp only [Complex.star_def, Complex.conj_ofReal]
      have hsq := sqrt_mul_self_cast ((u.1 q + 1) * u.1 p)
      linear_combination Complex.I * hsq
    · simp [Nat.eq_zero_of_not_pos hp]
  rw [hd1, hd2]
  push_cast; ring

/-- Diagonal mixed inner product `⟨Ã^{(p,q)} |u⟩, S̃^{(p,q)} |u⟩⟩ = i (u_q - u_p)`. -/
theorem inner_opA_opS_symUnitVec_self {d N : ℕ} [NeZero d] {p q : ZMod d} (hpq : p ≠ q)
    (u : WeightVec d N) :
    ⟪opA p q (symUnitVec u), opS p q (symUnitVec u)⟫_ℂ =
      Complex.I * ((u.1 q : ℂ) - (u.1 p : ℂ)) := by
  rw [← inner_conj_symm, inner_opS_opA_symUnitVec_self hpq]
  simp only [map_mul, Complex.conj_I, map_sub, Complex.conj_natCast]
  ring

/-! ### Section 3: Finite-sum `symUnitVec` expansions and `mkCodeFromZero` evaluation -/

private theorem conj_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

/-- Squared norm of a finite linear combination of orthonormal vectors `symUnitVec`. -/
theorem norm_sum_symUnitVec_sq {d N : ℕ} [NeZero d] (S : Finset (WeightVec d N))
    (c : WeightVec d N → ℂ) :
    ‖∑ u ∈ S, c u • symUnitVec u‖ ^ 2 = ∑ u ∈ S, Complex.normSq (c u) := by
  have hnorm_sq : ((‖∑ u ∈ S, c u • symUnitVec u‖ ^ 2 : ℝ) : ℂ) =
      ⟪∑ u ∈ S, c u • symUnitVec u, ∑ u ∈ S, c u • symUnitVec u⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ u ∈ S, c u • symUnitVec u)).symm
  have hC : ((‖∑ u ∈ S, c u • symUnitVec u‖ ^ 2 : ℝ) : ℂ) =
      ((∑ u ∈ S, Complex.normSq (c u) : ℝ) : ℂ) := by
    rw [hnorm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_symUnitVec,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [hu, ↓reduceIte]
    exact Complex.mul_conj (c u)
  exact Complex.ofReal_injective hC

/-- Normalization criterion for a finite sum of `symUnitVec` vectors. -/
theorem norm_sum_symUnitVec_eq_one_iff {d N : ℕ} [NeZero d] (S : Finset (WeightVec d N))
    (c : WeightVec d N → ℂ) :
    ‖∑ u ∈ S, c u • symUnitVec u‖ = 1 ↔ ∑ u ∈ S, Complex.normSq (c u) = 1 := by
  constructor
  · intro h
    rw [← norm_sum_symUnitVec_sq, h, one_pow]
  · intro h
    have hsq : ‖∑ u ∈ S, c u • symUnitVec u‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sum_symUnitVec_sq, h, one_pow]
    nlinarith [norm_nonneg (∑ u ∈ S, c u • symUnitVec u)]

/-- Any linear combination of `symUnitVec u` with `u ∈ U_{d,N,0}` is fixed by `Z̄_d`. -/
theorem opZ_sum_symUnitVec_eq_self {d N : ℕ} [NeZero d] (S : Finset (WeightVec d N))
    (c : WeightVec d N → ℂ) (hU : ∀ u ∈ S, u ∈ Uset d N 0) :
    opZ d N (∑ u ∈ S, c u • symUnitVec u) = ∑ u ∈ S, c u • symUnitVec u := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_smul, opZ_symUnitVec, mem_Uset_iff.mp (hU u hu), WeylHeisenberg.rootOfUnity_zero,
    one_smul]

/-- Basis coefficient of `symUnitVec u` in `symBasis d N`. -/
theorem symBasis_repr_symUnitVec {d N : ℕ} [NeZero d] (u w : WeightVec d N) :
    (symBasis d N).repr (symUnitVec u) w =
      if w = u then ((Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ)⁻¹) else 0 := by
  rw [symUnitVec_def, map_smul, ← symBasis_apply u, Module.Basis.repr_self, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases h : w = u
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Basis coefficient of a finite sum `∑ u ∈ S, c u • symUnitVec u`. -/
theorem symBasis_repr_sum_symUnitVec {d N : ℕ} [NeZero d] (S : Finset (WeightVec d N))
    (c : WeightVec d N → ℂ) (w : WeightVec d N) :
    (symBasis d N).repr (∑ u ∈ S, c u • symUnitVec u) w =
      if w ∈ S then c w * ((Real.sqrt (Nat.multinomial Finset.univ w.1 : ℝ) : ℂ)⁻¹) else 0 := by
  have hsum : ∀ (T : Finset (WeightVec d N)) (g : WeightVec d N → symSpace d N),
      (symBasis d N).repr (∑ u ∈ T, g u) w = ∑ u ∈ T, (symBasis d N).repr (g u) w := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, map_add, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum]
  by_cases hw : w ∈ S
  · simp only [hw, ↓reduceIte]
    rw [Finset.sum_eq_single w]
    · simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, symBasis_repr_symUnitVec,
        ↓reduceIte]
    · intro u _ huw
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, symBasis_repr_symUnitVec,
        huw.symm, ↓reduceIte, mul_zero]
    · intro h; exact absurd hw h
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu => ?_
    have huw : w ≠ u := fun heq => hw (heq ▸ hu)
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, symBasis_repr_symUnitVec,
      huw, ↓reduceIte, mul_zero]

/-- Support characterization for a finite sum of `symUnitVec` vectors. -/
theorem mem_symSupport_sum_symUnitVec_iff {d N : ℕ} [NeZero d] (S : Finset (WeightVec d N))
    (c : WeightVec d N → ℂ) (w : WeightVec d N) :
    w ∈ symSupport (∑ u ∈ S, c u • symUnitVec u) ↔ w ∈ S ∧ c w ≠ 0 := by
  rw [mem_symSupport_iff, symBasis_repr_sum_symUnitVec]
  by_cases hw : w ∈ S
  · have hpos : (Real.sqrt (Nat.multinomial Finset.univ w.1 : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.multinomial_pos _ _)))))
    simp [hw, hpos]
  · simp [hw]

/-- Expansion of `mkCodeFromZero ... (logicalKet k)` when `|0̄⟩ = ∑ u ∈ S, c u • |u⟩`. -/
theorem mkCodeFromZero_logicalKet_sum {d N : ℕ} [NeZero d] (hN : Nat.Coprime N d)
    (S : Finset (WeightVec d N)) (c : WeightVec d N → ℂ)
    (hnorm : ‖∑ u ∈ S, c u • symUnitVec u‖ = 1)
    (hZ : opZ d N (∑ u ∈ S, c u • symUnitVec u) = ∑ u ∈ S, c u • symUnitVec u) (k : ZMod d) :
    mkCodeFromZero hN (∑ u ∈ S, c u • symUnitVec u) hnorm hZ (logicalKet k) =
      ∑ u ∈ S, c u • symUnitVec (shiftWeight u k) := by
  rw [mkCodeFromZero_apply_logicalKet, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, opX_pow_symUnitVec, ZMod.natCast_zmod_val]

/-- Support characterization for `mkCodeFromZero` built from `∑ u ∈ S, c u • |u⟩`. -/
theorem mem_symSupport_mkCodeFromZero_iff {d N : ℕ} [NeZero d] (hN : Nat.Coprime N d)
    (S : Finset (WeightVec d N)) (c : WeightVec d N → ℂ)
    (hnorm : ‖∑ u ∈ S, c u • symUnitVec u‖ = 1)
    (hZ : opZ d N (∑ u ∈ S, c u • symUnitVec u) = ∑ u ∈ S, c u • symUnitVec u) (w : WeightVec d N) :
    w ∈ symSupport (mkCodeFromZero hN (∑ u ∈ S, c u • symUnitVec u) hnorm hZ (logicalKet 0)) ↔
      w ∈ S ∧ c w ≠ 0 := by
  rw [mkCodeFromZero_apply_logicalKet, ZMod.val_zero, pow_zero, one_apply_eq_self,
    mem_symSupport_sum_symUnitVec_iff]

/-- Diagonal expectation `⟨k̄ | D̃^{(l)} | k̄⟩` for `mkCodeFromZero` of a finite sum. -/
theorem inner_mkCodeFromZero_opD_sum {d N : ℕ} [NeZero d] (hN : Nat.Coprime N d)
    (S : Finset (WeightVec d N)) (c : WeightVec d N → ℂ)
    (hnorm : ‖∑ u ∈ S, c u • symUnitVec u‖ = 1)
    (hZ : opZ d N (∑ u ∈ S, c u • symUnitVec u) = ∑ u ∈ S, c u • symUnitVec u)
    (k l : ZMod d) :
    ⟪mkCodeFromZero hN (∑ u ∈ S, c u • symUnitVec u) hnorm hZ (logicalKet k),
      opD l (mkCodeFromZero hN (∑ u ∈ S, c u • symUnitVec u) hnorm hZ (logicalKet k))⟫_ℂ =
      ∑ u ∈ S, (Complex.normSq (c u) : ℂ) *
        ((u.1 (l - k) : ℂ) - (u.1 (l + 1 - k) : ℂ)) := by
  rw [mkCodeFromZero_logicalKet_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [inner_sum, Finset.sum_eq_single u]
  · simp only [map_smul, inner_smul_left, inner_smul_right, inner_symUnitVec_opD_symUnitVec,
      ↓reduceIte, shiftWeight_apply]
    have hns : (Complex.normSq (c u) : ℂ) = c u * starRingEnd ℂ (c u) :=
      (Complex.mul_conj (c u)).symm
    have hadd : l + 1 - k = l - k + 1 := by ring
    rw [hadd, ← mul_assoc, ← hns]
  · intro v _ hvu
    rw [map_smul, inner_smul_left, inner_smul_right, inner_symUnitVec_opD_symUnitVec]
    have hne : shiftWeight u k ≠ shiftWeight v k := fun h => hvu (by
      calc v = shiftWeight (shiftWeight v k) (-k) := by
                rw [shiftWeight_shiftWeight, add_neg_cancel, shiftWeight_zero]
        _ = shiftWeight (shiftWeight u k) (-k) := by rw [h]
        _ = u := by rw [shiftWeight_shiftWeight, add_neg_cancel, shiftWeight_zero])
    simp [hne]
  · intro h; exact absurd hu h

/-- Quadratic expectation `⟨D̃^{(p)} k̄ | D̃^{(q)} k̄⟩` for `mkCodeFromZero` of a finite sum. -/
theorem inner_opD_opD_mkCodeFromZero_sum {d N : ℕ} [NeZero d] (hN : Nat.Coprime N d)
    (S : Finset (WeightVec d N)) (c : WeightVec d N → ℂ)
    (hnorm : ‖∑ u ∈ S, c u • symUnitVec u‖ = 1)
    (hZ : opZ d N (∑ u ∈ S, c u • symUnitVec u) = ∑ u ∈ S, c u • symUnitVec u)
    (k p q : ZMod d) :
    ⟪opD p (mkCodeFromZero hN (∑ u ∈ S, c u • symUnitVec u) hnorm hZ (logicalKet k)),
      opD q (mkCodeFromZero hN (∑ u ∈ S, c u • symUnitVec u) hnorm hZ (logicalKet k))⟫_ℂ =
      ∑ u ∈ S, (Complex.normSq (c u) : ℂ) *
        (((u.1 (p - k) : ℂ) - (u.1 (p + 1 - k) : ℂ)) *
          ((u.1 (q - k) : ℂ) - (u.1 (q + 1 - k) : ℂ))) := by
  rw [mkCodeFromZero_logicalKet_sum, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [inner_sum, Finset.sum_eq_single u]
  · simp only [map_smul, inner_smul_left, inner_smul_right, inner_opD_opD_symUnitVec,
      ↓reduceIte, shiftWeight_apply]
    have hns : (Complex.normSq (c u) : ℂ) = c u * starRingEnd ℂ (c u) :=
      (Complex.mul_conj (c u)).symm
    have hp1 : p + 1 - k = p - k + 1 := by ring
    have hq1 : q + 1 - k = q - k + 1 := by ring
    rw [hp1, hq1, ← mul_assoc, ← hns]
  · intro v _ hvu
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_opD_opD_symUnitVec]
    have hne : shiftWeight u k ≠ shiftWeight v k := fun h => hvu (by
      calc v = shiftWeight (shiftWeight v k) (-k) := by
                rw [shiftWeight_shiftWeight, add_neg_cancel, shiftWeight_zero]
        _ = shiftWeight (shiftWeight u k) (-k) := by rw [h]
        _ = u := by rw [shiftWeight_shiftWeight, add_neg_cancel, shiftWeight_zero])
    simp [hne]
  · intro h; exact absurd hu h

/-- Diagonal quadratic dit-flip expectation `⟨flipOp Γ p q k̄ | flipOp Υ r s k̄⟩` when distinct
elements of `S` have `4 < l1Dist u v`. -/
theorem inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist {d N : ℕ} [NeZero d] (hN : Nat.Coprime N d)
    (S : Finset (WeightVec d N)) (c : WeightVec d N → ℂ)
    (hnorm : ‖∑ u ∈ S, c u • symUnitVec u‖ = 1)
    (hZ : opZ d N (∑ u ∈ S, c u • symUnitVec u) = ∑ u ∈ S, c u • symUnitVec u)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 4 < l1Dist u v)
    (Γ Υ : FlipKind) {p q r s : ZMod d} (hpq : p ≠ q) (hrs : r ≠ s) (k : ZMod d) :
    ⟪flipOp Γ p q (mkCodeFromZero hN (∑ u ∈ S, c u • symUnitVec u) hnorm hZ (logicalKet k)),
      flipOp Υ r s (mkCodeFromZero hN (∑ u ∈ S, c u • symUnitVec u) hnorm hZ (logicalKet k))⟫_ℂ =
      ∑ u ∈ S, (Complex.normSq (c u) : ℂ) *
        ⟪flipOp Γ p q (symUnitVec (shiftWeight u k)),
          flipOp Υ r s (symUnitVec (shiftWeight u k))⟫_ℂ := by
  rw [mkCodeFromZero_logicalKet_sum, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [inner_sum, Finset.sum_eq_single u]
  · rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    have hns : (Complex.normSq (c u) : ℂ) = starRingEnd ℂ (c u) * c u :=
      (conj_mul_self_eq_normSq (c u)).symm
    rw [← mul_assoc, ← hns]
  · intro v hv hvu
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    have hdv : 4 < l1Dist (shiftWeight u k) (shiftWeight v k) := by
      rw [l1Dist_shiftWeight]
      exact hdist u hu v hv hvu.symm
    rw [inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt Γ Υ hpq hrs hdv, mul_zero, mul_zero]
  · intro h; exact absurd hu h

end Papers.arxiv_2410_02407
