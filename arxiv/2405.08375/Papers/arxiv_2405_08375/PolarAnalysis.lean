module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Corbo Esposito, Rosa Fera,
   Francesco Romeo, "OliVier: an Oil and Vinegar based cryptosystem", arXiv:2405.08375v1,
   https://arxiv.org/abs/2405.08375v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08375/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2405_08375.Cryptosystem
public import Papers.arxiv_2405_08375.HilbertSeries
public import Papers.arxiv_2405_08375.SupportMinors

/-!
# Polar Form Rank Analysis, Role of `Λ`, Probabilistic Oil-Space Attack, and Known Attacks

This module formalizes Sections 5, 6, and the algebraic/complexity definitions of Section 7 of
Corbo Esposito, Fera, and Romeo (`arXiv:2405.08375v1`):
- Subsection 5.1: canonical and hidden Oil subspaces `𝒪'` and `𝒪 = S⁻¹ 𝒪'`,
  matrix representations `x^T N x` and polar matrices `N' = N^T + N`, Remark 5.1, Lemma 5.2,
  Lemma 5.3, Lemma 5.4,
  and an explicit witness achieving `rank(N') = 2v`.
- Subsection 5.2: compact block matrix `Λ'`, a counterexample to the prose
  remark that every block `T₁, T₂, T₃, T₄` of an invertible block matrix `T` must be invertible,
  and the sharp Schur-complement elimination `F' = (T₁ - T₂ T₄⁻¹ T₃) F + T₂ T₄⁻¹ Q'`.
- Subsection 5.3: polar decoupling
  `𝒫'(a, b) = 0 ↔ ℱ'(a, b) = 0 ∧ Q'(a, b) = 0`, vanishing of homogeneous OV maps on `𝒪`, and the
  exact rank identity `rank(B) = rank(Q_eval) ≤ u` for the verification matrix `B` in
  Algorithm 5.5.
- Section 6 and Section 7: explicit MinRank reduction for
  attack `(E₁)` proving every OliVier public key admits a MinRank solution of rank at most `2v`,
  along with `(E₁)`, `(E₂)`, `(E₃)` complexity formulas and proposed parameter sets.

## Main declarations

* `Papers.arxiv_2405_08375.canonicalOilSubspace`, `hiddenOilSubspace`, `polyPolarMatrix`.
* `Papers.arxiv_2405_08375.remark_5_1_polarMatrix_oil_block_zero`,
  `lemma_5_2_rank_polarMatrix_le`, `lemma_5_3_polarMatrix_conj`, `lemma_5_4_ker_polarMatrix`,
  `exists_ov_polarMatrix_rank_eq_two_mul`.
* `Papers.arxiv_2405_08375.block_invertible_subblock_not_invertible_counterexample`,
  `block_transform_schur_decomposition`.
* `Papers.arxiv_2405_08375.publicKey_polar_eq_zero_iff`, `oilAttackMatrix_rank_eq_quad_rank`.
* `Papers.arxiv_2405_08375.olivierPolarMinRankTuple`, `attack_E1_isMinRankSolution`,
  `attack_E1_complexity`, `xlComplexity`, `f4Complexity`, `OlivierSecurityLevel`.

## Source correspondence

* Polar form of Oil and Vinegar equation (`main.tex:696-771`, Remark 5.1, Lemmas 5.2–5.4).
* The role of `Λ` (`main.tex:773-814`).
* Probabilistic attack and Algorithm 5.5 (`main.tex:816-902`).
* Known attacks `(E₁)`, `(E₂)`, `(E₃)` and proposed parameters (`main.tex:908-966`).

## Formalization Notes

* In Subsection 5.2 (`main.tex:793-812`), an invertible block matrix `T = [T₁ T₂; T₃ T₄]` need not
  have all four subblocks invertible (for example, `Λ' = [I Λ; 0 I]` has `T₃ = 0`), and the final
  symbol in `F' = (T₁ - T₂ T₄⁻¹ T₃) F + T₂ T₄⁻¹ Q` (`main.tex:812`) is `Q'`. Both the counterexample
  (`block_invertible_subblock_not_invertible_counterexample`) and the sharp Schur-complement theorem
  under `IsUnit T₄.det` (`block_transform_schur_decomposition`) are proved here.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08375

open MvPolynomial
open scoped Matrix

local instance instFactPrimeTwoPolar : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod2_self_add (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma oilDegree_sum_eq {n : ℕ} (v : ℕ) (d : Fin n →₀ ℕ) :
    oilDegree v d = (Finset.univ.filter (fun i : Fin n ↦ v ≤ i.1)).sum fun i ↦ d i := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [oilDegree_add, oilDegree_single, ih]
    simp [Finset.sum_add_distrib, Finsupp.single_apply]

/-! ### Subsection 5.1: Oil subspaces and polar matrices (`main.tex:696-771`) -/

/-- The canonical Oil subspace `𝒪' = { w ∈ 𝔽₂^n | ∀ k < v, w_k = 0 }` (`main.tex:701`). -/
def canonicalOilSubspace (n v : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { w | ∀ k : Fin n, k.1 < v → w k = 0 }
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha k hk := by simp [ha k hk]

@[simp]
lemma mem_canonicalOilSubspace_iff {n v : ℕ} {w : Fin n → ZMod 2} :
    w ∈ canonicalOilSubspace n v ↔ ∀ k : Fin n, k.1 < v → w k = 0 := Iff.rfl

/-- Dimension `dim_{𝔽₂}(𝒪') = n - v` for `v ≤ n`. -/
theorem finrank_canonicalOilSubspace {n v : ℕ} (hv : v ≤ n) :
    Module.finrank (ZMod 2) (canonicalOilSubspace n v) = n - v := by
  let e : (Fin (n - v) → ZMod 2) ≃ₗ[ZMod 2] canonicalOilSubspace n v :=
    { toFun := fun z ↦ ⟨joinVinegarOil hv 0 z, fun k hk ↦ by simp [joinVinegarOil_def, hk]⟩
      map_add' := fun z₁ z₂ ↦ by
        ext i; simp only [Submodule.coe_add, Pi.add_apply, joinVinegarOil_def]
        split_ifs <;> simp
      map_smul' := fun c z ↦ by
        ext i; simp only [SetLike.val_smul, Pi.smul_apply, joinVinegarOil_def, RingHom.id_apply]
        split_ifs <;> simp
      invFun := fun w r ↦ w.1 ⟨v + r.1, by omega⟩
      left_inv := fun z ↦ by ext r; simp
      right_inv := fun w ↦ by
        ext i
        have hzero : (fun j : Fin v ↦ w.1 (Fin.castLE hv j)) = 0 := by
          ext j; exact w.2 (Fin.castLE hv j) j.2
        have hsp := congrFun (joinVinegarOil_split hv w.1) i
        rwa [hzero] at hsp }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- The hidden Oil subspace `𝒪 = S⁻¹ 𝒪'` (`main.tex:703`). -/
def hiddenOilSubspace (n v : ℕ) (S : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  (canonicalOilSubspace n v).comap S.1.mulVecLin

@[simp]
lemma mem_hiddenOilSubspace_iff {n v : ℕ} {S : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    {x : Fin n → ZMod 2} :
    x ∈ hiddenOilSubspace n v S ↔ S.1 *ᵥ x ∈ canonicalOilSubspace n v := Iff.rfl

/-- Dimension `dim_{𝔽₂}(𝒪) = n - v` for `v ≤ n`. -/
theorem finrank_hiddenOilSubspace {n v : ℕ} (hv : v ≤ n)
    (S : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    Module.finrank (ZMod 2) (hiddenOilSubspace n v S) = n - v := by
  let e : canonicalOilSubspace n v ≃ₗ[ZMod 2] hiddenOilSubspace n v S :=
    { toFun := fun w ↦ ⟨(S⁻¹).val *ᵥ w.1, by
        rw [mem_hiddenOilSubspace_iff, Matrix.mulVec_mulVec]; simp⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (Matrix.mulVec_add _ w₁.1 w₂.1)
      map_smul' := fun c w ↦ Subtype.ext (Matrix.mulVec_smul _ c w.1)
      invFun := fun x ↦ ⟨S.1 *ᵥ x.1, x.2⟩
      left_inv := fun w ↦ by ext1; simp [Matrix.mulVec_mulVec]
      right_inv := fun x ↦ by ext1; simp [Matrix.mulVec_mulVec] }
  rw [← e.finrank_eq, finrank_canonicalOilSubspace hv]

/-- Matrix quadratic evaluation `x ↦ x^T N x` on `𝔽₂^n` (`main.tex:708`). -/
def quadMatrixEval {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) : ZMod 2 :=
  dotProduct x (N *ᵥ x)

/-- Polar matrix `N' = N^T + N` associated to `N ∈ 𝔽₂^{n × n}` (`main.tex:714`). -/
def polarMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Nᵀ + N

@[simp]
lemma polarMatrix_transpose {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (polarMatrix N)ᵀ = polarMatrix N := by
  ext j k
  simp [polarMatrix, add_comm]

/-- For `q(x) = x^T N x`, both `rawPolarForm` and `polarForm` equal `x^T (N^T + N) y`
(`main.tex:711-714`). -/
theorem polarForm_quadMatrixEval {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 2))
    (x y : Fin n → ZMod 2) :
    rawPolarForm (quadMatrixEval N) x y = dotProduct x (polarMatrix N *ᵥ y) ∧
      polarForm (quadMatrixEval N) x y = dotProduct x (polarMatrix N *ᵥ y) := by
  have h0 : quadMatrixEval N 0 = 0 := by simp [quadMatrixEval]
  have hraw : rawPolarForm (quadMatrixEval N) x y = dotProduct x (polarMatrix N *ᵥ y) := by
    simp only [rawPolarForm_def, quadMatrixEval, polarMatrix, Matrix.mulVec_add, Matrix.add_mulVec,
      dotProduct_add, add_dotProduct]
    have hyx : dotProduct y (N *ᵥ x) = dotProduct x (Nᵀ *ᵥ y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hyx]
    set a := dotProduct x (N *ᵥ x)
    set b := dotProduct x (N *ᵥ y)
    set c := dotProduct x (Nᵀ *ᵥ y)
    set d := dotProduct y (N *ᵥ y)
    calc a + c + (b + d) + a + d
      _ = (a + a) + (d + d) + (c + b) := by ring
      _ = c + b := by rw [zmod2_self_add, zmod2_self_add, add_zero, zero_add]
  exact ⟨hraw, by rw [← rawPolarForm_eq_polarForm_of_map_zero h0, hraw]⟩

/-- Canonical `n × n` polar matrix of a polynomial `p ∈ 𝔽₂[x₁, ..., xₙ]` whose `(j, k)`-entry is
`p'(eⱼ, eₖ)`. -/
def polyPolarMatrix {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun j k ↦ polarForm (fun z ↦ eval z p) (Pi.single j 1) (Pi.single k 1)

@[simp]
lemma polyPolarMatrix_transpose {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) :
    (polyPolarMatrix p)ᵀ = polyPolarMatrix p := by
  ext j k
  simp [polyPolarMatrix, polarForm_symm]

/-- Bilinear matrix representation `p'(x, y) = x^T (polyPolarMatrix p) y` for every fully quadratic
polynomial `p` over `𝔽₂`. -/
theorem polarForm_eq_polyPolarMatrix {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2))
    (hp : IsFullyQuadratic p) (x y : Fin n → ZMod 2) :
    polarForm (fun z ↦ eval z p) x y = dotProduct x (polyPolarMatrix p *ᵥ y) := by
  let B := polarBilinForm p hp
  rw [← polarBilinForm_apply p hp x y]
  change B x y = dotProduct x (polyPolarMatrix p *ᵥ y)
  have hx : x = ∑ j : Fin n, x j • Pi.single j 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ k : Fin n, y k • Pi.single k 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    B, polarBilinForm_apply]
  simp only [dotProduct, Matrix.mulVec, polyPolarMatrix, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Predicate that `N ∈ 𝔽₂^{n × n}` has zero lower-right `(n - v) × (n - v)` oil-oil block. -/
def IsOVMatrix {n : ℕ} (v : ℕ) (N : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ j k : Fin n, v ≤ j.1 → v ≤ k.1 → N j k = 0

/-- Remark 5.1 (`\label{rmk:Ni'}`, `main.tex:715-727`):
1. If `N` has zero oil-oil block (`IsOVMatrix v N`), then `polarMatrix N` also has zero oil-oil
   block (`ν_{jk} = 0` for `j, k ≥ v`).
2. Directly on polynomials, for every Oil-and-Vinegar polynomial `p` (`IsOilVinegar v p`),
   `polyPolarMatrix p` has zero oil-oil block (`IsOVMatrix v (polyPolarMatrix p)`). -/
theorem remark_5_1_polarMatrix_oil_block_zero {n v : ℕ}
    {N : Matrix (Fin n) (Fin n) (ZMod 2)} (hN : IsOVMatrix v N) :
    IsOVMatrix v (polarMatrix N) := by
  intro j k hj hk
  simp [polarMatrix, hN j k hj hk, hN k j hk hj]

theorem remark_5_1_polyPolarMatrix_oil_block_zero {n v : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : IsOilVinegar v p) :
    IsOVMatrix v (polyPolarMatrix p) := by
  intro j k hj hk
  simp only [polyPolarMatrix, Matrix.of_apply]
  by_cases hjk : j = k
  · subst hjk; exact polarForm_self _ _
  · have hmon : ∀ d : Fin n →₀ ℕ, oilDegree v d ≤ 1 → ∀ c : ZMod 2,
        polarForm (fun z ↦ eval z (monomial d c)) (Pi.single j 1) (Pi.single k 1) = 0 := by
      intro d hod c
      have hzero_one : d j = 0 ∨ d k = 0 := by
        by_contra! hboth
        have hsum2 : d j + d k ≤ oilDegree v d := by
          rw [oilDegree_sum_eq, ← Finset.sum_pair hjk]
          exact Finset.sum_le_sum_of_subset fun r hr ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        omega
      have hdrop : ∀ (a : Fin n) (u : Fin n → ZMod 2), d a = 0 →
          eval (Pi.single a 1 + u) (monomial d c) = eval u (monomial d c) := by
        intro a u hda
        simp only [eval_monomial, Finsupp.prod]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun h ↦ Finsupp.mem_support_iff.mp hi (h ▸ hda)
        simp [Pi.single_eq_of_ne hia]
      rcases hzero_one with hdj | hdk
      · simp only [polarForm_def, hdrop j (Pi.single k 1) hdj]
        have hj0 := hdrop j 0 hdj
        rw [add_zero] at hj0
        rw [hj0]
        set ek := eval (Pi.single k 1) (monomial d c)
        set e0 := eval 0 (monomial d c)
        calc ek + e0 + ek + e0 = (ek + ek) + (e0 + e0) := by ring
          _ = 0 := by rw [zmod2_self_add, zmod2_self_add, add_zero]
      · rw [polarForm_symm]
        simp only [polarForm_def, hdrop k (Pi.single j 1) hdk]
        have hk0 := hdrop k 0 hdk
        rw [add_zero] at hk0
        rw [hk0]
        set ej := eval (Pi.single j 1) (monomial d c)
        set e0 := eval 0 (monomial d c)
        calc ej + e0 + ej + e0 = (ej + ej) + (e0 + e0) := by ring
          _ = 0 := by rw [zmod2_self_add, zmod2_self_add, add_zero]
    conv_lhs => rw [p.as_sum]
    simp only [polarForm_def, map_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    simpa only [polarForm_def] using hmon d (((isOilVinegar_def v p).mp hp).2 d hd) (p.coeff d)

/-- Vanishing of the polar form of an Oil-and-Vinegar polynomial on `𝒪'` and of `g = f ∘ S` on
`𝒪 = S⁻¹ 𝒪'` (`main.tex:700-703`). -/
theorem polarForm_eq_zero_on_canonicalOilSubspace {n v : ℕ}
    {f : MvPolynomial (Fin n) (ZMod 2)} (hf : IsOilVinegar v f)
    {x y : Fin n → ZMod 2} (hx : x ∈ canonicalOilSubspace n v)
    (hy : y ∈ canonicalOilSubspace n v) :
    polarForm (fun z ↦ eval z f) x y = 0 := by
  rw [polarForm_eq_polyPolarMatrix f hf.isFullyQuadratic]
  simp only [dotProduct, Matrix.mulVec]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hjv : j.1 < v
  · simp [hx j hjv]
  · rw [Finset.sum_eq_zero]
    · simp
    · intro k _
      by_cases hkv : k.1 < v
      · simp [hy k hkv]
      · rw [remark_5_1_polyPolarMatrix_oil_block_zero hf j k (not_lt.mp hjv) (not_lt.mp hkv),
          zero_mul]

theorem polarForm_eq_zero_on_hiddenOilSubspace {n v : ℕ}
    {f : MvPolynomial (Fin n) (ZMod 2)} (hf : IsOilVinegar v f)
    (S : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    {x y : Fin n → ZMod 2} (hx : x ∈ hiddenOilSubspace n v S)
    (hy : y ∈ hiddenOilSubspace n v S) :
    polarForm (fun z ↦ eval z (compLinear S.1 f)) x y = 0 := by
  have heq : polarForm (fun z ↦ eval z (compLinear S.1 f)) x y =
      polarForm (fun z ↦ eval z f) (S.1 *ᵥ x) (S.1 *ᵥ y) := by
    simp [polarForm_def, eval_compLinear, Matrix.mulVec_add]
  rw [heq]
  exact polarForm_eq_zero_on_canonicalOilSubspace hf hx hy

/-- Lemma 5.2 (`\label{lem:rkNi}`, `main.tex:728-733`): every `n × n` matrix `N'` over `𝔽₂` with
zero oil-oil block (`IsOVMatrix v N'`, in particular `polarMatrix N` and `polyPolarMatrix f`) has
`rank(N') ≤ 2v`. -/
theorem lemma_5_2_rank_polarMatrix_le {n v : ℕ}
    {N' : Matrix (Fin n) (Fin n) (ZMod 2)} (hN' : IsOVMatrix v N') :
    N'.rank ≤ 2 * v := by
  by_cases hvn : v ≤ n
  · let E₁ : Matrix (Fin n) (Fin v) (ZMod 2) :=
      Matrix.of fun j r ↦ if j.1 = r.1 then 1 else 0
    let R₁ : Matrix (Fin v) (Fin n) (ZMod 2) :=
      Matrix.of fun r k ↦ N' (Fin.castLE hvn r) k
    let L₂ : Matrix (Fin n) (Fin v) (ZMod 2) :=
      Matrix.of fun j r ↦ if v ≤ j.1 then N' j (Fin.castLE hvn r) else 0
    let E₂ : Matrix (Fin v) (Fin n) (ZMod 2) :=
      Matrix.of fun r k ↦ if r.1 = k.1 then 1 else 0
    have hdecomp : N' = E₁ * R₁ + L₂ * E₂ := by
      ext j k
      simp only [Matrix.add_apply, Matrix.mul_apply, E₁, R₁, L₂, E₂, Matrix.of_apply]
      by_cases hjv : j.1 < v
      · have hnot : ¬ v ≤ j.1 := not_le.mpr hjv
        simp only [hnot, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
        let r₀ : Fin v := ⟨j.1, hjv⟩
        rw [Finset.sum_eq_single r₀]
        · have hcast : Fin.castLE hvn r₀ = j := Fin.ext rfl
          simp [r₀, hcast]
        · intro r _ hr
          have hne : j.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ r₀) habs
      · have hjge : v ≤ j.1 := not_lt.mp hjv
        have hsum1 : (∑ x : Fin v, (if j.1 = x.1 then (1 : ZMod 2) else 0) *
            N' (Fin.castLE hvn x) k) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : j.1 ≠ r.1 := by omega
          simp [hne]
        rw [hsum1, zero_add]
        simp only [hjge, ↓reduceIte]
        by_cases hkv : k.1 < v
        · let r₀ : Fin v := ⟨k.1, hkv⟩
          rw [Finset.sum_eq_single r₀]
          · have hcast : Fin.castLE hvn r₀ = k := Fin.ext rfl
            simp [r₀, hcast]
          · intro r _ hr
            have hne : r.1 ≠ k.1 := fun h ↦ hr (Fin.ext h)
            simp [hne]
          · intro habs; exact absurd (Finset.mem_univ r₀) habs
        · rw [hN' j k hjge (not_lt.mp hkv)]
          symm
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : r.1 ≠ k.1 := by omega
          simp [hne]
    have hr1 : (E₁ * R₁).rank ≤ v :=
      (Matrix.rank_mul_le_left E₁ R₁).trans (Matrix.rank_le_width E₁)
    have hr2 : (L₂ * E₂).rank ≤ v :=
      (Matrix.rank_mul_le_left L₂ E₂).trans (Matrix.rank_le_width L₂)
    have hsup : LinearMap.range (E₁ * R₁ + L₂ * E₂).mulVecLin ≤
        LinearMap.range (E₁ * R₁).mulVecLin ⊔ LinearMap.range (L₂ * E₂).mulVecLin := by
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (E₁ * R₁).mulVecLin) (LinearMap.range (L₂ * E₂).mulVecLin)
    have hr_add : (E₁ * R₁ + L₂ * E₂).rank ≤ (E₁ * R₁).rank + (L₂ * E₂).rank := by
      have hm := Submodule.finrank_mono hsup
      change Module.finrank (ZMod 2) (LinearMap.range (E₁ * R₁ + L₂ * E₂).mulVecLin) ≤
        Module.finrank (ZMod 2) (LinearMap.range (E₁ * R₁).mulVecLin) +
          Module.finrank (ZMod 2) (LinearMap.range (L₂ * E₂).mulVecLin)
      omega
    calc N'.rank = (E₁ * R₁ + L₂ * E₂).rank := by rw [hdecomp]
      _ ≤ (E₁ * R₁).rank + (L₂ * E₂).rank := hr_add
      _ ≤ 2 * v := by omega
  · exact (Matrix.rank_le_height N').trans (by omega)

/-- Lemma 5.3 (`main.tex:735-744`): if `M` and `S^T N S` define the same quadratic evaluation map
`x ↦ x^T M x = (S x)^T N (S x)` on `𝔽₂^n`, then `A = S^T N S - M` is symmetric and the polar
matrices satisfy `M' = S^T N' S`. -/
theorem lemma_5_3_polarMatrix_conj {n : ℕ}
    (N M S : Matrix (Fin n) (Fin n) (ZMod 2))
    (heval : ∀ x : Fin n → ZMod 2, quadMatrixEval M x = quadMatrixEval N (S *ᵥ x)) :
    (Sᵀ * N * S - M)ᵀ = Sᵀ * N * S - M ∧
      polarMatrix M = Sᵀ * polarMatrix N * S := by
  have hSNS : ∀ x : Fin n → ZMod 2, quadMatrixEval N (S *ᵥ x) = quadMatrixEval (Sᵀ * N * S) x := by
    intro x
    have hvec : S *ᵥ x = x ᵥ* Sᵀ := by
      ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    have hdp : ∀ (u : Fin n → ZMod 2) (A : Matrix (Fin n) (Fin n) (ZMod 2)) (w : Fin n → ZMod 2),
        dotProduct (u ᵥ* A) w = dotProduct u (A *ᵥ w) := fun u A w ↦ by
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      exact Finset.sum_comm
    calc quadMatrixEval N (S *ᵥ x)
      _ = dotProduct (x ᵥ* Sᵀ) (N *ᵥ (S *ᵥ x)) := by unfold quadMatrixEval; rw [hvec]
      _ = dotProduct x (Sᵀ *ᵥ (N *ᵥ (S *ᵥ x))) := hdp x Sᵀ _
      _ = dotProduct x ((Sᵀ * N * S) *ᵥ x) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = quadMatrixEval (Sᵀ * N * S) x := rfl
  set A := Sᵀ * N * S - M
  have hA0 : ∀ x : Fin n → ZMod 2, quadMatrixEval A x = 0 := by
    intro x
    have hx := (heval x).trans (hSNS x)
    unfold quadMatrixEval at hx ⊢
    simp only [A, Matrix.sub_mulVec, dotProduct_sub, ← hx, sub_self]
  have hAsym : Aᵀ = A := by
    ext j k
    have hpol := (polarForm_quadMatrixEval A (Pi.single k 1) (Pi.single j 1)).1
    simp only [rawPolarForm_def, hA0, add_zero] at hpol
    have hrhs : dotProduct (Pi.single k 1 : Fin n → ZMod 2) (polarMatrix A *ᵥ Pi.single j 1) =
        A j k + A k j := by
      simp [polarMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hrhs] at hpol
    have hadd := congrArg (· + A k j) hpol.symm
    rw [zero_add, add_assoc, zmod2_self_add, add_zero] at hadd
    exact hadd.symm
  refine ⟨hAsym, ?_⟩
  have hdiff : Sᵀ * polarMatrix N * S - polarMatrix M = Aᵀ + A := by
    ext j k
    simp only [polarMatrix, A, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc]
    rw [zmod2_sub_eq_add, zmod2_sub_eq_add, zmod2_sub_eq_add]
    ring
  have hA2 : Aᵀ + A = 0 := by
    rw [hAsym]
    ext j k
    exact zmod2_self_add (A j k)
  rw [hA2] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- Polynomial version of Lemma 5.3: `polyPolarMatrix (compLinear S p) = S^T (polyPolarMatrix p) S`
for every fully quadratic polynomial `p` over `𝔽₂`. -/
theorem polyPolarMatrix_compLinear {n : ℕ} (S : Matrix (Fin n) (Fin n) (ZMod 2))
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : IsFullyQuadratic p) :
    polyPolarMatrix (compLinear S p) = Sᵀ * polyPolarMatrix p * S := by
  ext j k
  simp only [polyPolarMatrix, Matrix.of_apply]
  have hpol : polarForm (fun z ↦ eval z (compLinear S p)) (Pi.single j 1) (Pi.single k 1) =
      polarForm (fun z ↦ eval z p) (S *ᵥ Pi.single j 1) (S *ᵥ Pi.single k 1) := by
    simp [polarForm_def, eval_compLinear, Matrix.mulVec_add]
  have hcol : ∀ r : Fin n, S *ᵥ Pi.single r 1 = fun a ↦ S a r := fun r ↦ by
    ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hpol, polarForm_eq_polyPolarMatrix p hp, hcol j, hcol k, Matrix.mul_assoc]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [polyPolarMatrix, Matrix.of_apply]

/-- Lemma 5.4 (`\label{lem:kerNi}`, `main.tex:746-766`): let `N' ∈ 𝔽₂^{n × n}` have zero oil-oil
block (`IsOVMatrix v N'`), let `S ∈ GLₙ(𝔽₂)`, and let `M' = S^T N' S`. If `rank(N') = 2v`, then:
1. `ker(N') ≤ 𝒪'` (and strictly `ker(N') < 𝒪'` whenever `0 < v`),
2. `ker(M') = S⁻¹ ker(N')`, and
3. `dim_{𝔽₂} ker(M') = n - 2v`. -/
theorem lemma_5_4_ker_polarMatrix {n v : ℕ}
    {N' : Matrix (Fin n) (Fin n) (ZMod 2)} (hOV : IsOVMatrix v N')
    (S : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hrank : N'.rank = 2 * v) :
    LinearMap.ker N'.mulVecLin ≤ canonicalOilSubspace n v ∧
      (0 < v → LinearMap.ker N'.mulVecLin < canonicalOilSubspace n v) ∧
      LinearMap.ker (S.1ᵀ * N' * S.1).mulVecLin =
        (LinearMap.ker N'.mulVecLin).comap S.1.mulVecLin ∧
      Module.finrank (ZMod 2) (LinearMap.ker (S.1ᵀ * N' * S.1).mulVecLin) = n - 2 * v := by
  have h2v_le : 2 * v ≤ n := hrank ▸ Matrix.rank_le_height N'
  have hvn : v ≤ n := by omega
  have hkerN_dim : Module.finrank (ZMod 2) (LinearMap.ker N'.mulVecLin) = n - 2 * v := by
    have hrn := LinearMap.finrank_range_add_finrank_ker N'.mulVecLin
    have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    have hran : Module.finrank (ZMod 2) (LinearMap.range N'.mulVecLin) = 2 * v := hrank
    omega
  let projVin : canonicalOilSubspace n v →ₗ[ZMod 2] (Fin v → ZMod 2) :=
    { toFun := fun w r ↦ (N' *ᵥ w.1) (Fin.castLE hvn r)
      map_add' := fun w₁ w₂ ↦ by ext r; simp [Matrix.mulVec_add]
      map_smul' := fun c w ↦ by ext r; simp [Matrix.mulVec_smul] }
  have hker_proj : (LinearMap.ker projVin).map (canonicalOilSubspace n v).subtype =
      LinearMap.ker N'.mulVecLin ⊓ canonicalOilSubspace n v := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right, Submodule.mem_inf, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨hwO, hproj⟩
      refine ⟨?_, hwO⟩
      ext j
      by_cases hjv : j.1 < v
      · exact congrFun hproj ⟨j.1, hjv⟩
      · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkv : k.1 < v
        · simp [hwO k hkv]
        · rw [hOV j k (not_lt.mp hjv) (not_lt.mp hkv), zero_mul]
    · rintro ⟨hNw, hwO⟩
      refine ⟨hwO, ?_⟩
      ext r
      exact congrFun hNw (Fin.castLE hvn r)
  have hdim_inf : n - 2 * v ≤
      Module.finrank (ZMod 2) (LinearMap.ker N'.mulVecLin ⊓ canonicalOilSubspace n v :
        Submodule (ZMod 2) (Fin n → ZMod 2)) := by
    rw [← hker_proj, (Submodule.equivMapOfInjective (canonicalOilSubspace n v).subtype
      Subtype.val_injective (LinearMap.ker projVin)).symm.finrank_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker projVin
    have hdom := finrank_canonicalOilSubspace hvn
    have hran : Module.finrank (ZMod 2) (LinearMap.range projVin) ≤ v :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  have hinf_eq : LinearMap.ker N'.mulVecLin ⊓ canonicalOilSubspace n v =
      LinearMap.ker N'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have hker_le : LinearMap.ker N'.mulVecLin ≤ canonicalOilSubspace n v :=
    hinf_eq ▸ inf_le_right
  have hstrict : 0 < v → LinearMap.ker N'.mulVecLin < canonicalOilSubspace n v := by
    intro hv0
    refine lt_of_le_of_ne hker_le fun heq ↦ ?_
    have hd := congrArg (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦ Module.finrank (ZMod 2) W)
      heq
    rw [hkerN_dim, finrank_canonicalOilSubspace hvn] at hd
    omega
  have hS_inv : Function.LeftInverse ((S⁻¹).valᵀ.mulVecLin) (S.1ᵀ.mulVecLin) := by
    intro u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    have hmul : S.1 * (S⁻¹).val = 1 := by simp
    rw [hmul, Matrix.transpose_one, Matrix.one_mulVec]
  have hkerM : LinearMap.ker (S.1ᵀ * N' * S.1).mulVecLin =
      (LinearMap.ker N'.mulVecLin).comap S.1.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec]
    exact ⟨fun hx ↦ by
      have := congrArg ((S⁻¹).valᵀ.mulVecLin) hx
      simpa [Matrix.mulVecLin_apply] using (hS_inv (N' *ᵥ (S.1 *ᵥ x))).symm.trans this,
      fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩
  have hdimM : Module.finrank (ZMod 2) (LinearMap.ker (S.1ᵀ * N' * S.1).mulVecLin) = n - 2 * v := by
    rw [hkerM]
    let e : LinearMap.ker N'.mulVecLin ≃ₗ[ZMod 2]
        (LinearMap.ker N'.mulVecLin).comap S.1.mulVecLin :=
      { toFun := fun w ↦ ⟨(S⁻¹).val *ᵥ w.1, by
          simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
          simp⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext (Matrix.mulVec_add _ w₁.1 w₂.1)
        map_smul' := fun c w ↦ Subtype.ext (Matrix.mulVec_smul _ c w.1)
        invFun := fun x ↦ ⟨S.1 *ᵥ x.1, x.2⟩
        left_inv := fun w ↦ by ext1; simp [Matrix.mulVec_mulVec]
        right_inv := fun x ↦ by ext1; simp [Matrix.mulVec_mulVec] }
    rw [← e.finrank_eq, hkerN_dim]
  exact ⟨hker_le, hstrict, hkerM, hdimM⟩

/-- Standing-hypothesis non-vacuity witness for Lemma 5.4: for every `v, n` with `2v ≤ n`, the
homogeneous degree-2 Oil-and-Vinegar polynomial `f(x) = ∑_{r < v} x_r x_{v + r}` has
`rank(polyPolarMatrix f) = 2v`. -/
theorem exists_ov_polarMatrix_rank_eq_two_mul {n v : ℕ} (h2v : 2 * v ≤ n) :
    ∃ f : MvPolynomial (Fin n) (ZMod 2),
      f.IsHomogeneous 2 ∧ IsOilVinegar v f ∧ (polyPolarMatrix f).rank = 2 * v := by
  let f : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ r : Fin v, X ⟨r.1, by omega⟩ * X ⟨v + r.1, by omega⟩
  have hf_hom : f.IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun r _ ↦ (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  have hx1 : ∀ k : Fin n, (X k : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := fun k ↦ by
    rw [X, totalDegree]; refine Finset.sup_le fun m hm ↦ ?_
    rw [Finset.mem_singleton.mp (support_monomial_subset hm)]; simp
  have hf_ov : IsOilVinegar v f := by
    have hterm : ∀ r : Fin v,
        IsOilVinegar v (X ⟨r.1, by omega⟩ * X ⟨v + r.1, by omega⟩ :
          MvPolynomial (Fin n) (ZMod 2)) := by
      intro r
      rw [isOilVinegar_def]
      refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add (hx1 _) (hx1 _)), fun d hd ↦ ?_⟩
      rw [X, X, monomial_mul_monomial, mul_one] at hd
      rw [Finset.mem_singleton.mp (support_monomial_subset hd), oilDegree_add, oilDegree_single,
        oilDegree_single]
      have hnot : ¬ v ≤ (⟨r.1, by omega⟩ : Fin n).1 := not_le.mpr r.2
      simp only [hnot, ↓reduceIte, zero_add]
      split_ifs <;> omega
    dsimp only [f]
    induction (Finset.univ : Finset (Fin v)) using Finset.induction_on with
    | empty => simp
    | insert r s hrs ih =>
      rw [Finset.sum_insert hrs]
      exact isOilVinegar_add (hterm r) ih
  refine ⟨f, hf_hom, hf_ov, ?_⟩
  apply le_antisymm
    (lemma_5_2_rank_polarMatrix_le (remark_5_1_polyPolarMatrix_oil_block_zero hf_ov))
  let P₀ : Matrix (Fin (2 * v)) (Fin (2 * v)) (ZMod 2) :=
    (polyPolarMatrix f).submatrix (Fin.castLE h2v) (Fin.castLE h2v)
  let σ : Fin (2 * v) → Fin (2 * v) := fun a ↦
    if ha : a.1 < v then ⟨v + a.1, by omega⟩ else ⟨a.1 - v, by omega⟩
  have hP₀_entry : ∀ a b : Fin (2 * v), P₀ a b = if b = σ a then 1 else 0 := by
    intro a b
    simp only [P₀, Matrix.submatrix_apply, polyPolarMatrix, Matrix.of_apply, polarForm_def, f,
      map_sum, map_mul, eval_X, Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    let ea : Fin n → ZMod 2 := Pi.single (Fin.castLE h2v a) 1
    let eb : Fin n → ZMod 2 := Pi.single (Fin.castLE h2v b) 1
    change ∑ r : Fin v,
        ((ea ⟨r.1, by omega⟩ + eb ⟨r.1, by omega⟩) *
            (ea ⟨v + r.1, by omega⟩ + eb ⟨v + r.1, by omega⟩) +
          ea ⟨r.1, by omega⟩ * ea ⟨v + r.1, by omega⟩ +
          eb ⟨r.1, by omega⟩ * eb ⟨v + r.1, by omega⟩) =
      if b = σ a then 1 else 0
    have hterm : ∀ r : Fin v,
        ((ea ⟨r.1, by omega⟩ + eb ⟨r.1, by omega⟩) *
            (ea ⟨v + r.1, by omega⟩ + eb ⟨v + r.1, by omega⟩) +
          ea ⟨r.1, by omega⟩ * ea ⟨v + r.1, by omega⟩ +
          eb ⟨r.1, by omega⟩ * eb ⟨v + r.1, by omega⟩) =
        if (a.1 = r.1 ∧ b.1 = v + r.1) ∨ (b.1 = r.1 ∧ a.1 = v + r.1) then 1 else 0 := by
      intro r
      have hne_rv : ∀ u : Fin (2 * v),
          (Pi.single (Fin.castLE h2v u) 1 : Fin n → ZMod 2) ⟨r.1, by omega⟩ *
            (Pi.single (Fin.castLE h2v u) 1 : Fin n → ZMod 2) ⟨v + r.1, by omega⟩ = 0 := by
        intro u
        by_cases hur : u.1 = r.1
        · have hne2 : (⟨v + r.1, by omega⟩ : Fin n) ≠ Fin.castLE h2v u := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [Pi.single_eq_of_ne hne2]
        · have hne1 : (⟨r.1, by omega⟩ : Fin n) ≠ Fin.castLE h2v u := by
            intro h; exact hur (congrArg Fin.val h).symm
          simp [Pi.single_eq_of_ne hne1]
      dsimp only [ea, eb]
      rw [hne_rv a, hne_rv b, add_zero, add_zero]
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_castLE]
      have hv_gt : r.1 < v := r.2
      split_ifs <;> first | omega | decide
    simp_rw [hterm]
    by_cases ha : a.1 < v
    · let r₀ : Fin v := ⟨a.1, ha⟩
      rw [Finset.sum_eq_single r₀]
      · have hv0 : v ≠ 0 := by omega
        simp [σ, ha, r₀, Fin.ext_iff, hv0, eq_comm]
      · intro r _ hr
        have h1 : a.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
        have h2 : a.1 ≠ v + r.1 := by omega
        simp [h1, h2]
      · intro habs; exact absurd (Finset.mem_univ r₀) habs
    · let r₀ : Fin v := ⟨a.1 - v, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · have hav : v + (a.1 - v) = a.1 := by omega
        have hne_ar : a.1 ≠ a.1 - v := by omega
        simp [σ, ha, r₀, Fin.ext_iff, hav, hne_ar]
      · intro r _ hr
        have h1 : a.1 ≠ r.1 := by omega
        have h2 : a.1 ≠ v + r.1 := by
          intro h; apply hr; ext; simp [r₀]; omega
        simp [h1, h2]
      · intro habs; exact absurd (Finset.mem_univ r₀) habs
  have hσ_inv : ∀ a : Fin (2 * v), σ (σ a) = a := by
    intro a; ext
    by_cases ha : a.1 < v
    · have hnot : ¬ v + a.1 < v := by omega
      simp [σ, ha, hnot]
    · have hlt : a.1 - v < v := by omega
      simp [σ, ha, hlt]; omega
  have hP₀_sq : P₀ * P₀ = 1 := by
    ext a c
    simp only [Matrix.mul_apply, hP₀_entry, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp only [↓reduceIte, one_mul]
      by_cases hca : c = a
      · subst hca; simp [hσ_inv]
      · have hne : c ≠ σ (σ a) := by rwa [hσ_inv]
        simp [hne, Ne.symm hca]
    · intro b _ hb; simp [hb]
    · intro habs; exact absurd (Finset.mem_univ (σ a)) habs
  have hdet_ne : P₀.det ≠ 0 := by
    intro hd0
    have h1 := congrArg Matrix.det hP₀_sq
    rw [Matrix.det_mul, hd0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hrP₀ : P₀.rank = 2 * v := by
    rw [Matrix.rank_of_det_ne_zero hdet_ne, Fintype.card_fin]
  exact hrP₀ ▸ Matrix.rank_submatrix_le _ _ _

/-! ### Subsection 5.2: Role of `Λ` and Schur complement (`main.tex:773-814`) -/

/-- The compact upper-unitriangular block matrix `Λ' = [I Λ; 0 I]` (`main.tex:777-780`). -/
def compactMixingBlock {n u : ℕ} (Λ : Matrix (Fin n) (Fin u) (ZMod 2)) :
    Matrix (Fin n ⊕ Fin u) (Fin n ⊕ Fin u) (ZMod 2) :=
  Matrix.fromBlocks 1 Λ 0 1

@[simp]
theorem det_compactMixingBlock {n u : ℕ} (Λ : Matrix (Fin n) (Fin u) (ZMod 2)) :
    (compactMixingBlock Λ).det = 1 := by
  simp [compactMixingBlock]

/-- Counterexample to the prose claim in Subsection 5.2 (`main.tex:793-797`): an invertible block
matrix `T = [T₁ T₂; T₃ T₄]` need not have all four blocks invertible — indeed `Λ' = [I I; 0 I]` has
`det(Λ') = 1` while `T₃ = 0` is singular, and `J = [0 I; I 0]` has `det(J) = 1` over `𝔽₂` while
both diagonal blocks `T₁ = 0` and `T₄ = 0` are singular. -/
theorem block_invertible_subblock_not_invertible_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ T₁ T₂ T₃ T₄ : Matrix (Fin n) (Fin n) (ZMod 2),
      IsUnit (Matrix.fromBlocks T₁ T₂ T₃ T₄).det ∧ ¬ IsUnit T₁.det ∧ ¬ IsUnit T₄.det := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Z : Matrix (Fin n) (Fin n) (ZMod 2) := 0
  let I : Matrix (Fin n) (Fin n) (ZMod 2) := 1
  refine ⟨Z, I, I, Z, ?_, ?_, ?_⟩
  · have hsq : Matrix.fromBlocks Z I I Z * Matrix.fromBlocks Z I I Z = 1 := by
      simp [Z, I, Matrix.fromBlocks_multiply]
    have hdet := congrArg Matrix.det hsq
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  · simp [Z, Matrix.det_zero]
  · simp [Z, Matrix.det_zero]

/-- Action of a scalar matrix `A ∈ R^{α × β}` on a vector of `R`-module elements `v : β → M`. -/
def matrixActVec {R M α β : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype β]
    (A : Matrix α β R) (v : β → M) : α → M :=
  fun i ↦ ∑ j : β, A i j • v j

private lemma matrixActVec_mul {R M α β γ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype β] [Fintype γ]
    (A : Matrix α β R) (B : Matrix β γ R) (v : γ → M) :
    matrixActVec (A * B) v = matrixActVec A (matrixActVec B v) := by
  ext i
  simp only [matrixActVec, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

private lemma matrixActVec_add_right {R M α β : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype β] (A : Matrix α β R) (u v : β → M) :
    matrixActVec A (u + v) = matrixActVec A u + matrixActVec A v := by
  ext i
  simp [matrixActVec, smul_add, Finset.sum_add_distrib]

private lemma sub_matrixActVec {R M α β : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype β] (A B : Matrix α β R) (v : β → M) :
    matrixActVec (A - B) v = matrixActVec A v - matrixActVec B v := by
  ext i
  simp [matrixActVec, sub_smul, Finset.sum_sub_distrib]

/-- Sharp Schur-complement elimination for Subsection 5.2 (`main.tex:797-812`): for any block
matrix `T = [T₁ T₂; T₃ T₄]` with `T₄` invertible (`IsUnit T₄.det`), setting `F' = T₁ F + T₂ Q` and
`Q' = T₃ F + T₄ Q`:
1. `Q = T₄⁻¹ (Q' - T₃ F)`,
2. `F' = (T₁ - T₂ T₄⁻¹ T₃) F + (T₂ T₄⁻¹) Q'`,
3. `T` is invertible iff the Schur complement `T₁ - T₂ T₄⁻¹ T₃` is invertible, and
4. when `F` consists of Oil-and-Vinegar polynomials and `Q` of fully quadratic polynomials over
   `𝔽₂`, `(T₁ - T₂ T₄⁻¹ T₃) F` consists of Oil-and-Vinegar polynomials and `Q'` of fully quadratic
   polynomials. -/
theorem block_transform_schur_decomposition {n u v : ℕ}
    (T₁ : Matrix (Fin n) (Fin n) (ZMod 2))
    (T₂ : Matrix (Fin n) (Fin u) (ZMod 2))
    (T₃ : Matrix (Fin u) (Fin n) (ZMod 2))
    (T₄ : Matrix (Fin u) (Fin u) (ZMod 2))
    (hT₄ : IsUnit T₄.det)
    (F : Fin n → MvPolynomial (Fin n) (ZMod 2))
    (Q : Fin u → MvPolynomial (Fin n) (ZMod 2))
    (hF : ∀ i, IsOilVinegar v (F i))
    (hQ : ∀ j, IsFullyQuadratic (Q j)) :
    let F' := matrixActVec T₁ F + matrixActVec T₂ Q
    let Q' := matrixActVec T₃ F + matrixActVec T₄ Q
    let Scomp := T₁ - T₂ * T₄⁻¹ * T₃
    Q = matrixActVec T₄⁻¹ (Q' - matrixActVec T₃ F) ∧
      F' = matrixActVec Scomp F + matrixActVec (T₂ * T₄⁻¹) Q' ∧
      (IsUnit (Matrix.fromBlocks T₁ T₂ T₃ T₄).det ↔ IsUnit Scomp.det) ∧
      (∀ i, IsOilVinegar v (matrixActVec Scomp F i)) ∧
      (∀ j, IsFullyQuadratic (Q' j)) := by
  dsimp only
  have hinvL : T₄⁻¹ * T₄ = 1 := Matrix.nonsing_inv_mul T₄ hT₄
  have hQ_rec : Q = matrixActVec T₄⁻¹ ((matrixActVec T₃ F + matrixActVec T₄ Q) -
      matrixActVec T₃ F) := by
    rw [add_sub_cancel_left, ← matrixActVec_mul, hinvL]
    ext j
    simp [matrixActVec, Matrix.one_apply]
  have hF'_rec : matrixActVec T₁ F + matrixActVec T₂ Q =
      matrixActVec (T₁ - T₂ * T₄⁻¹ * T₃) F +
        matrixActVec (T₂ * T₄⁻¹) (matrixActVec T₃ F + matrixActVec T₄ Q) := by
    rw [sub_matrixActVec, matrixActVec_add_right, ← matrixActVec_mul, ← matrixActVec_mul,
      Matrix.mul_assoc T₂ T₄⁻¹ T₄, hinvL, Matrix.mul_one]
    abel
  have hdet_iff : IsUnit (Matrix.fromBlocks T₁ T₂ T₃ T₄).det ↔
      IsUnit (T₁ - T₂ * T₄⁻¹ * T₃).det := by
    let _ : Invertible T₄ := (Matrix.isUnit_iff_isUnit_det _).mpr hT₄ |>.invertible
    have hinv_eq : (⅟T₄ : Matrix (Fin u) (Fin u) (ZMod 2)) = T₄⁻¹ :=
      (Matrix.inv_eq_left_inv (invOf_mul_self T₄)).symm
    have hblk := Matrix.fromBlocks_eq_of_invertible₂₂ T₁ T₂ T₃ T₄
    have hd := congrArg Matrix.det hblk
    simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, mul_one, hinv_eq] at hd
    rw [hd, IsUnit.mul_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hT₄⟩⟩
  have hOV_sum : ∀ i, IsOilVinegar v (matrixActVec (T₁ - T₂ * T₄⁻¹ * T₃) F i) := by
    intro i
    dsimp only [matrixActVec]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert r s hrs ih =>
      rw [Finset.sum_insert hrs]
      exact isOilVinegar_add (isOilVinegar_smul _ (hF r)) ih
  have hQuad_sum : ∀ j, IsFullyQuadratic ((matrixActVec T₃ F + matrixActVec T₄ Q) j) := by
    intro j
    rw [isFullyQuadratic_iff, Pi.add_apply]
    have h1 : (matrixActVec T₃ F j).totalDegree ≤ 2 := by
      dsimp only [matrixActVec]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert r s hrs ih =>
        rw [Finset.sum_insert hrs]
        refine (totalDegree_add _ _).trans (max_le ?_ ih)
        exact (totalDegree_smul_le _ _).trans (isFullyQuadratic_iff.mp (hF r).isFullyQuadratic)
    have h2 : (matrixActVec T₄ Q j).totalDegree ≤ 2 := by
      dsimp only [matrixActVec]
      induction (Finset.univ : Finset (Fin u)) using Finset.induction_on with
      | empty => simp
      | insert r s hrs ih =>
        rw [Finset.sum_insert hrs]
        refine (totalDegree_add _ _).trans (max_le ?_ ih)
        exact (totalDegree_smul_le _ _).trans (isFullyQuadratic_iff.mp (hQ r))
    exact (totalDegree_add _ _).trans (max_le h1 h2)
  exact ⟨hQ_rec, hF'_rec, hdet_iff, hOV_sum, hQuad_sum⟩

/-! ### Subsection 5.3: Probabilistic Oil-space attack (`main.tex:816-902`) -/

/-- Polar decoupling (`main.tex:844-848`): for any OliVier secret key `sk` and `a, b ∈ 𝔽₂^n`,
`𝒫'(a, b) = 0` if and only if both `ℱ'(a, b) = 0` and `Q'(a, b) = 0`. -/
theorem publicKey_polar_eq_zero_iff {n v u : ℕ} (sk : OlivierSecretKey n v u)
    (a b : Fin n → ZMod 2) :
    (∀ k : Fin (n + u), polarForm (fun x ↦ eval x (sk.publicKey k)) a b = 0) ↔
      (∀ i : Fin n, polarForm (fun x ↦ eval x (sk.hiddenOVMap i)) a b = 0) ∧
        (∀ j : Fin u, polarForm (fun x ↦ eval x (sk.quadMap j)) a b = 0) := by
  have hlin : ∀ i : Fin n,
      polarForm (fun x ↦ eval x (sk.publicKey (Fin.castAdd u i))) a b =
        polarForm (fun x ↦ eval x (sk.hiddenOVMap i)) a b +
          ∑ j : Fin u, sk.mixingMatrix i j * polarForm (fun x ↦ eval x (sk.quadMap j)) a b := by
    intro i
    let row : Fin u → ZMod 2 := fun j ↦ sk.mixingMatrix i j
    change polarForm (fun x ↦ eval x (sk.publicKey (Fin.castAdd u i))) a b =
      polarForm (fun x ↦ eval x (sk.hiddenOVMap i)) a b +
        ∑ j : Fin u, row j * polarForm (fun x ↦ eval x (sk.quadMap j)) a b
    simp only [publicKey_castAdd, polarForm_def, map_add, map_sum, map_mul, eval_C]
    change _ + ∑ j, row j * eval (a + b) (sk.quadMap j) +
        (_ + ∑ j, row j * eval a (sk.quadMap j)) +
        (_ + ∑ j, row j * eval b (sk.quadMap j)) +
        (_ + ∑ j, row j * eval 0 (sk.quadMap j)) = _
    have hsum : (∑ j : Fin u, row j * eval (a + b) (sk.quadMap j)) +
        (∑ j : Fin u, row j * eval a (sk.quadMap j)) +
        (∑ j : Fin u, row j * eval b (sk.quadMap j)) +
        (∑ j : Fin u, row j * eval 0 (sk.quadMap j)) =
        ∑ j : Fin u, row j *
          (eval (a + b) (sk.quadMap j) + eval a (sk.quadMap j) +
            eval b (sk.quadMap j) + eval 0 (sk.quadMap j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← hsum]
    ring
  constructor
  · intro hP
    have hQ : ∀ j : Fin u, polarForm (fun x ↦ eval x (sk.quadMap j)) a b = 0 := fun j ↦ by
      simpa using hP (Fin.natAdd n j)
    refine ⟨fun i ↦ ?_, hQ⟩
    have hi := hP (Fin.castAdd u i)
    rw [hlin i] at hi
    simpa [hQ] using hi
  · rintro ⟨hF, hQ⟩ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [hlin i, hF i]
      simp [hQ]
    · simpa using hQ j

/-- Every homogeneous degree-2 Oil-and-Vinegar map vanishes identically on `𝒪'` (`main.tex:835`),
and hence `hiddenOVMap` vanishes identically on `𝒪 = S⁻¹ 𝒪'`. -/
theorem hiddenOVMap_eq_zero_on_hiddenOilSubspace {n v u : ℕ} (sk : OlivierSecretKey n v u)
    (hhom : ∀ i, (sk.centralMap i).IsHomogeneous 2)
    {x : Fin n → ZMod 2} (hx : x ∈ hiddenOilSubspace n v sk.coordChange) (i : Fin n) :
    eval x (sk.hiddenOVMap i) = 0 := by
  simp only [OlivierSecretKey.hiddenOVMap_def, eval_compLinear]
  set w := sk.coordChange.1 *ᵥ x
  have hw : w ∈ canonicalOilSubspace n v := hx
  let p := sk.centralMap i
  change eval w p = 0
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  by_contra hne0
  simp only [eval_monomial, Finsupp.prod] at hne0
  have hall_ge : ∀ k ∈ d.support, v ≤ k.1 := by
    intro k hk
    by_contra hlt
    have hwk : w k = 0 := hw k (not_le.mp hlt)
    have hdk : d k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have hprod0 : ∏ j ∈ d.support, w j ^ d j = 0 :=
      Finset.prod_eq_zero hk (by rw [hwk, zero_pow hdk])
    exact hne0 (by rw [hprod0, mul_zero])
  have hod_eq : oilDegree v d = d.degree := by
    rw [oilDegree_sum_eq, Finsupp.degree_apply]
    symm
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall_ge k hk⟩
    · intro k _ hk
      exact Finsupp.notMem_support_iff.mp hk
  have hd_deg : d.degree = 2 := by
    rw [(hhom i).degree_eq_sum_deg_support hd, Finsupp.degree_apply]
  have hod_le : oilDegree v d ≤ 1 :=
    ((isOilVinegar_def v p).mp (sk.isOilVinegar_centralMap i)).2 d hd
  omega

/-- Evaluation matrix `B` in Step 4 of Algorithm 5.5 (`main.tex:858-901`) whose rows are
`𝒫(v₁), ..., 𝒫(v_r)`. -/
def oilAttackMatrix {n v u r : ℕ} (sk : OlivierSecretKey n v u)
    (vVec : Fin r → Fin n → ZMod 2) : Matrix (Fin r) (Fin (n + u)) (ZMod 2) :=
  Matrix.of fun s k ↦ eval (vVec s) (sk.publicKey k)

/-- Auxiliary `r × u` evaluation matrix of `Q(v₁), ..., Q(v_r)`. -/
def quadAttackMatrix {n v u r : ℕ} (sk : OlivierSecretKey n v u)
    (vVec : Fin r → Fin n → ZMod 2) : Matrix (Fin r) (Fin u) (ZMod 2) :=
  Matrix.of fun s j ↦ eval (vVec s) (sk.quadMap j)

/-- Exact rank identity for Algorithm 5.5 (`main.tex:866-873, 892-899`): when `F` is homogeneous of
degree `2` and `v₁, ..., v_r ∈ 𝒪`, `𝒫(v_s) = (Λ Q(v_s), Q(v_s))`, so `rank(B) = rank(Q_eval) ≤ u`
(in particular `rank(B) ≤ n` when `u = n`). -/
theorem oilAttackMatrix_rank_eq_quad_rank {n v u r : ℕ} (sk : OlivierSecretKey n v u)
    (hhom : ∀ i, (sk.centralMap i).IsHomogeneous 2)
    (vVec : Fin r → Fin n → ZMod 2)
    (hvO : ∀ s : Fin r, vVec s ∈ hiddenOilSubspace n v sk.coordChange) :
    (oilAttackMatrix sk vVec).rank = (quadAttackMatrix sk vVec).rank ∧
      (oilAttackMatrix sk vVec).rank ≤ u := by
  let RΛ : Matrix (Fin u) (Fin (n + u)) (ZMod 2) :=
    Matrix.of fun j k ↦ Fin.addCases (fun i ↦ sk.mixingMatrix i j)
      (fun j' ↦ if j = j' then 1 else 0) k
  let E : Matrix (Fin (n + u)) (Fin u) (ZMod 2) :=
    Matrix.of fun k j ↦ if k = Fin.natAdd n j then 1 else 0
  have hfac1 : oilAttackMatrix sk vVec = quadAttackMatrix sk vVec * RΛ := by
    ext s k
    refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) k
    · simp only [oilAttackMatrix, quadAttackMatrix, RΛ, Matrix.of_apply, Matrix.mul_apply,
        publicKey_castAdd, Fin.addCases_left, map_add, map_sum, map_mul, eval_C,
        hiddenOVMap_eq_zero_on_hiddenOilSubspace sk hhom (hvO s) i, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · simp [oilAttackMatrix, quadAttackMatrix, RΛ, Matrix.mul_apply]
  have hfac2 : quadAttackMatrix sk vVec = oilAttackMatrix sk vVec * E := by
    ext s j
    simp only [quadAttackMatrix, oilAttackMatrix, E, Matrix.of_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.natAdd n j)]
    · simp
    · intro k _ hk; simp [hk]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hle1 : (oilAttackMatrix sk vVec).rank ≤ (quadAttackMatrix sk vVec).rank := by
    rw [hfac1]; exact Matrix.rank_mul_le_left _ _
  have hle2 : (quadAttackMatrix sk vVec).rank ≤ (oilAttackMatrix sk vVec).rank := by
    rw [hfac2]; exact Matrix.rank_mul_le_left _ _
  have heq : (oilAttackMatrix sk vVec).rank = (quadAttackMatrix sk vVec).rank :=
    le_antisymm hle1 hle2
  exact ⟨heq, heq.trans_le (Matrix.rank_le_width _)⟩

/-! ### Section 6 & Section 7: Known attacks `(E₁)`, `(E₂)`, `(E₃)` and parameters -/

/-- The `(u + 1)`-tuple of `n × n` polar matrices `(P'_i, P'_{n + 1}, ..., P'_{n + u})` targeted by
MinRank attack `(E₁)` (`main.tex:914-917`). -/
def olivierPolarMinRankTuple {n v u : ℕ} (sk : OlivierSecretKey n v u) (i : Fin n) :
    Fin (u + 1) → Matrix (Fin n) (Fin n) (ZMod 2) :=
  Fin.cons (polyPolarMatrix (sk.publicKey (Fin.castAdd u i)))
    fun j ↦ polyPolarMatrix (sk.publicKey (Fin.natAdd n j))

/-- Attack `(E₁)` MinRank reduction (`main.tex:914-917`): for every OliVier secret key `sk` and
every `i < n`, `lam = (1, λ_{i, 1}, ..., λ_{i, u}) ∈ 𝔽₂^{u + 1} \ {0}` satisfies
`∑_k lam_k P'^{(i)}_k = M'_i` and solves `(olivierPolarMinRankTuple sk i, 2v)`. -/
theorem attack_E1_isMinRankSolution {n v u : ℕ} (sk : OlivierSecretKey n v u) (i : Fin n) :
    let lam : Fin (u + 1) → ZMod 2 := Fin.cons 1 (sk.mixingMatrix i)
    (∑ k : Fin (u + 1), lam k • olivierPolarMinRankTuple sk i k =
      polyPolarMatrix (sk.hiddenOVMap i)) ∧
      IsMinRankSolution (olivierPolarMinRankTuple sk i) (2 * v) lam := by
  dsimp only
  let row : Fin u → ZMod 2 := fun j ↦ sk.mixingMatrix i j
  set lam : Fin (u + 1) → ZMod 2 := Fin.cons 1 (sk.mixingMatrix i)
  have hsum : ∑ k : Fin (u + 1), lam k • olivierPolarMinRankTuple sk i k =
      polyPolarMatrix (sk.hiddenOVMap i) := by
    rw [Fin.sum_univ_succ]
    simp only [lam, olivierPolarMinRankTuple, Fin.cons_zero, Fin.cons_succ, one_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      polyPolarMatrix, Matrix.of_apply, publicKey_castAdd, publicKey_natAdd, polarForm_def,
      map_add, map_sum, map_mul, eval_C]
    set xab := (Pi.single a 1 + Pi.single b 1 : Fin n → ZMod 2)
    set xa := (Pi.single a 1 : Fin n → ZMod 2)
    set xb := (Pi.single b 1 : Fin n → ZMod 2)
    change (eval xab (sk.hiddenOVMap i) + ∑ j, row j * eval xab (sk.quadMap j)) +
        (eval xa (sk.hiddenOVMap i) + ∑ j, row j * eval xa (sk.quadMap j)) +
        (eval xb (sk.hiddenOVMap i) + ∑ j, row j * eval xb (sk.quadMap j)) +
        (eval 0 (sk.hiddenOVMap i) + ∑ j, row j * eval 0 (sk.quadMap j)) +
        ∑ j, row j * (eval xab (sk.quadMap j) + eval xa (sk.quadMap j) +
          eval xb (sk.quadMap j) + eval 0 (sk.quadMap j)) =
      eval xab (sk.hiddenOVMap i) + eval xa (sk.hiddenOVMap i) +
        eval xb (sk.hiddenOVMap i) + eval 0 (sk.hiddenOVMap i)
    have hq_lin : (∑ j : Fin u, row j * eval xab (sk.quadMap j)) +
        (∑ j : Fin u, row j * eval xa (sk.quadMap j)) +
        (∑ j : Fin u, row j * eval xb (sk.quadMap j)) +
        (∑ j : Fin u, row j * eval 0 (sk.quadMap j)) =
        ∑ j : Fin u, row j *
          (eval xab (sk.quadMap j) + eval xa (sk.quadMap j) +
            eval xb (sk.quadMap j) + eval 0 (sk.quadMap j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    set qsum := ∑ j : Fin u, row j *
      (eval xab (sk.quadMap j) + eval xa (sk.quadMap j) +
        eval xb (sk.quadMap j) + eval 0 (sk.quadMap j))
    have hlhs : (eval xab (sk.hiddenOVMap i) + ∑ j, row j * eval xab (sk.quadMap j)) +
          (eval xa (sk.hiddenOVMap i) + ∑ j, row j * eval xa (sk.quadMap j)) +
          (eval xb (sk.hiddenOVMap i) + ∑ j, row j * eval xb (sk.quadMap j)) +
          (eval 0 (sk.hiddenOVMap i) + ∑ j, row j * eval 0 (sk.quadMap j)) + qsum =
        (eval xab (sk.hiddenOVMap i) + eval xa (sk.hiddenOVMap i) +
          eval xb (sk.hiddenOVMap i) + eval 0 (sk.hiddenOVMap i)) + (qsum + qsum) := by
      rw [← hq_lin]; ring
    rw [hlhs, zmod2_self_add, add_zero]
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [lam] at this
  have hrk_le : (polyPolarMatrix (sk.hiddenOVMap i)).rank ≤ 2 * v := by
    rw [OlivierSecretKey.hiddenOVMap_def,
      polyPolarMatrix_compLinear sk.coordChange.1
        (sk.isOilVinegar_centralMap i).isFullyQuadratic]
    have h1 := Matrix.rank_mul_le_right sk.coordChange.1ᵀ
      (polyPolarMatrix (sk.centralMap i))
    have h2 := Matrix.rank_mul_le_left
      (sk.coordChange.1ᵀ * polyPolarMatrix (sk.centralMap i)) sk.coordChange.1
    have h3 := lemma_5_2_rank_polarMatrix_le
      (remark_5_1_polyPolarMatrix_oil_block_zero (sk.isOilVinegar_centralMap i))
    exact h2.trans (h1.trans h3)
  exact ⟨hsum, isMinRankSolution_iff.mpr ⟨hlam_ne, hsum ▸ hrk_le⟩⟩

/-- Punctured Support Minors complexity `(u + 1)^3 * (2v + 1) * binom(4v + 2, 2v)^2` of Attack
`(E₁)` (`main.tex:918-921`). -/
theorem attack_E1_complexity (u v : ℕ) :
    supportMinorsComplexity (u + 1) (2 * v) =
      (u + 1) ^ 3 * (2 * v + 1) * ((4 * v + 2).choose (2 * v)) ^ 2 := by
  rw [supportMinorsComplexity_def, show 2 * (2 * v) + 2 = 4 * v + 2 by ring]

/-- Cumulative series `(1 - X)⁻¹ * HS_𝒫(X) = ∑_{d ≥ 0} (∑_{k ≤ d} H_𝒫(k)) X^d` for Attack `(E₂)`
(`main.tex:931-934`). -/
def xlCumulativeSeries (hs : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d ↦ ∑ k ∈ Finset.range (d + 1), PowerSeries.coeff k hs

private lemma coeff_xlCumulativeSeries (hs : PowerSeries ℤ) (d : ℕ) :
    PowerSeries.coeff d (xlCumulativeSeries hs) =
      ∑ k ∈ Finset.range (d + 1), PowerSeries.coeff k hs :=
  PowerSeries.coeff_mk d _

theorem xlCumulativeSeries_mul_one_sub_X (hs : PowerSeries ℤ) :
    xlCumulativeSeries hs * (1 - PowerSeries.X) = hs := by
  ext d
  rw [mul_sub, mul_one, map_sub, coeff_xlCumulativeSeries]
  cases d with
  | zero =>
    have hx0 : PowerSeries.coeff 0 (xlCumulativeSeries hs * PowerSeries.X) = 0 := by
      rw [← pow_one PowerSeries.X, mul_comm, PowerSeries.coeff_X_pow_mul']
      simp
    rw [hx0, sub_zero, Finset.sum_range_one]
  | succ d =>
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_mul_X_pow, coeff_xlCumulativeSeries,
      Finset.sum_range_succ]
    ring

/-- Attack `(E₂)` Block Wiedemann XL complexity `3 * binom(n, D_XL)^2 * binom(n, 2)`
(`main.tex:928-930`). -/
def xlComplexity (n dXL : ℕ) : ℕ :=
  3 * (n.choose dXL) ^ 2 * n.choose 2

/-- Attack `(E₃)` F4/F5 Gröbner-basis complexity `binom(n, d_reg)^ω` (`main.tex:937-940`). -/
def f4Complexity (n dReg ω : ℕ) : ℕ :=
  (n.choose dReg) ^ ω

/-- The three NIST-targeted parameter sets proposed in Section 7 (`main.tex:947-966`, Table 3). -/
inductive OlivierSecurityLevel : Type
  | sl1
  | sl3
  | sl5
  deriving DecidableEq, Repr

/-- Number of variables `n ∈ {320, 640, 1280}` (`main.tex:948, 958-962`). -/
def olivierProposedN : OlivierSecurityLevel → ℕ
  | .sl1 => 320
  | .sl3 => 640
  | .sl5 => 1280

/-- Number of vinegar variables `v ∈ {24, 29, 36}` (`main.tex:949, 958-962`). -/
def olivierProposedV : OlivierSecurityLevel → ℕ
  | .sl1 => 24
  | .sl3 => 29
  | .sl5 => 36

/-- Number of auxiliary quadratic equations `u = 2n` (`main.tex:948`). -/
def olivierProposedU (lvl : OlivierSecurityLevel) : ℕ :=
  2 * olivierProposedN lvl

/-- Target first fall degree `d_fall ∈ {12, 14, 17}` (`main.tex:949, 958-962`). -/
def olivierProposedDFall : OlivierSecurityLevel → ℕ
  | .sl1 => 12
  | .sl3 => 14
  | .sl5 => 17

@[simp] lemma olivierProposedN_sl1 : olivierProposedN .sl1 = 320 := by rfl
@[simp] lemma olivierProposedN_sl3 : olivierProposedN .sl3 = 640 := by rfl
@[simp] lemma olivierProposedN_sl5 : olivierProposedN .sl5 = 1280 := by rfl
@[simp] lemma olivierProposedV_sl1 : olivierProposedV .sl1 = 24 := by rfl
@[simp] lemma olivierProposedV_sl3 : olivierProposedV .sl3 = 29 := by rfl
@[simp] lemma olivierProposedV_sl5 : olivierProposedV .sl5 = 36 := by rfl
@[simp] lemma olivierProposedU_apply (lvl : OlivierSecurityLevel) :
    olivierProposedU lvl = 2 * olivierProposedN lvl := by rfl
@[simp] lemma olivierProposedDFall_sl1 : olivierProposedDFall .sl1 = 12 := by rfl
@[simp] lemma olivierProposedDFall_sl3 : olivierProposedDFall .sl3 = 14 := by rfl
@[simp] lemma olivierProposedDFall_sl5 : olivierProposedDFall .sl5 = 17 := by rfl

/-- Every proposed OliVier parameter tuple satisfies `0 < v`, `2v < n`, `u = 2n`, and `n + u = 3n`
(`main.tex:948-949`). -/
theorem olivierProposed_regime (lvl : OlivierSecurityLevel) :
    0 < olivierProposedV lvl ∧
      2 * olivierProposedV lvl < olivierProposedN lvl ∧
      olivierProposedU lvl = 2 * olivierProposedN lvl ∧
      olivierProposedN lvl + olivierProposedU lvl = 3 * olivierProposedN lvl := by
  cases lvl <;> decide

end Papers.arxiv_2405_08375

end
