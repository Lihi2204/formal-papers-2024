module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alex Kalbach, Ted Chinburg,
"LLL Algorithm for Lattice Basis Reduction", arXiv:2410.22196 (v1),
https://arxiv.org/abs/2410.22196v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_22196.RatBitBounds

/-!
# Cubic Intermediate Bit-Size Bounds and Per-Iteration LLL Complexity

Cubic `O(k³)` bit-size invariants on intermediate Gram–Schmidt vectors, Gram–Schmidt coefficients,
reduced basis entries, and Lovász ordering terms along `Papers.arxiv_2410_22196.lllRatTrace`,
together with `O(k³)` per-iteration arithmetic operation counts and `O(k⁹)` per-iteration
schoolbook bit-operation complexity bounds from Section 4 of Alex Kalbach and Ted Chinburg,
*LLL Algorithm for Lattice Basis Reduction* (`arXiv:2410.22196v1`).

## Main declarations

- **Cubic intermediate bit-size bounds**:
  `Papers.arxiv_2410_22196.ratBitSize_lllRatGso_lllRatTrace_le`,
  `Papers.arxiv_2410_22196.ratBitSize_lllRatReduceFrom_le`,
  `Papers.arxiv_2410_22196.ratBitSize_lllRatMu_lllRatReduceFrom_le`,
  `Papers.arxiv_2410_22196.ratBitSize_lllRatOrdering_lhs_le`.
- **Per-iteration arithmetic operation counts (`O(k³)`)**:
  `Papers.arxiv_2410_22196.ratDotArithOps`,
  `Papers.arxiv_2410_22196.lllRatGsoArithOps`,
  `Papers.arxiv_2410_22196.lllRatReduceStepArithOps`,
  `Papers.arxiv_2410_22196.lllRatOrderingArithOps`,
  `Papers.arxiv_2410_22196.lllRatStepArithOps`,
  `Papers.arxiv_2410_22196.lllRatStepArithOps_le_cube`.
- **Per-iteration schoolbook bit-operation complexity (`O(k⁹)`)**:
  `Papers.arxiv_2410_22196.ratOpBitCost`,
  `Papers.arxiv_2410_22196.ratVecPairBitCost`,
  `Papers.arxiv_2410_22196.lllRatGsoBitCost`,
  `Papers.arxiv_2410_22196.lllRatReducePairBitCost`,
  `Papers.arxiv_2410_22196.lllRatReduceFromBitCost`,
  `Papers.arxiv_2410_22196.lllRatOrderingBitCost`,
  `Papers.arxiv_2410_22196.lllRatStepBitCost`,
  `Papers.arxiv_2410_22196.lllRatStepBitCost_le`,
  `Papers.arxiv_2410_22196.lllRatStepBitCost_le_poly`.

## Source correspondence

Corresponds to Section 4 (`main.tex:604-606, 628-638`) of `main.tex`
(`arXiv:2410.22196v1`): `Papers.arxiv_2410_22196.ratBitSize_lllRatGso_lllRatTrace_le`,
`Papers.arxiv_2410_22196.ratBitSize_lllRatReduceFrom_le`,
`Papers.arxiv_2410_22196.lllRatStepArithOps_le_cube`,
`Papers.arxiv_2410_22196.lllRatStepBitCost_le`,
`Papers.arxiv_2410_22196.lllRatStepBitCost_le_poly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22196

open ZLattice
open scoped Matrix

section IntermediateBitBounds

private def StateBitBounds {n k : ℕ} (Q : Fin n → Fin k → ℚ) (bQ bG bMu bQG bGG : ℕ) : Prop :=
  (∀ j r, ratBitSize (Q j r) ≤ bQ) ∧
    (∀ j r, ratBitSize (lllRatGso Q j r) ≤ bG) ∧
    (∀ (i : Fin n) (p : ℕ) (hp : p ≤ i.1) (r : Fin k),
      ratBitSize (lllRatGsoPartial Q i p hp r) ≤ bG) ∧
    (∀ i j, ratBitSize (lllRatMu Q i j) ≤ bMu) ∧
    (∀ (i j : Fin n) (m : ℕ) (hm : m ≤ k),
      ratBitSize (ratDotPartial (Q i) (lllRatGso Q j) m hm) ≤ bQG) ∧
    (∀ (j : Fin n) (m : ℕ) (hm : m ≤ k),
      ratBitSize (ratDotPartial (lllRatGso Q j) (lllRatGso Q j) m hm) ≤ bGG)

private lemma stateBitBounds_mono {n k bQ bG bMu bQG bGG M : ℕ} {Q : Fin n → Fin k → ℚ}
    (h : StateBitBounds Q bQ bG bMu bQG bGG) (h1 : bQ ≤ M) (h2 : bG ≤ M) (h3 : bMu ≤ M)
    (h4 : bQG ≤ M) (h5 : bGG ≤ M) : StateBitBounds Q M M M M M :=
  ⟨fun j r ↦ (h.1 j r).trans h1, fun j r ↦ (h.2.1 j r).trans h2,
    fun i p hp r ↦ (h.2.2.1 i p hp r).trans h2, fun i j ↦ (h.2.2.2.1 i j).trans h3,
    fun i j m hm ↦ (h.2.2.2.2.1 i j m hm).trans h4,
    fun j m hm ↦ (h.2.2.2.2.2 j m hm).trans h5⟩

private lemma cube_poly_bounds {n k c : ℕ} (hnk : n ≤ k) (hk : 1 ≤ k) :
    1 ≤ k ^ 3 ∧ n ≤ k ^ 3 ∧ k ≤ k ^ 3 ∧ n * k ≤ k ^ 3 ∧ n * n ≤ k ^ 3 ∧
      n * n * k ≤ k ^ 3 ∧ c ≤ c * k ^ 3 ∧ c * n * k ≤ c * k ^ 3 ∧
      n * (2 * (c * n * k + c) + k) ≤ (4 * c + 1) * k ^ 3 := by
  have h1 := Nat.one_le_pow 3 k hk
  have hk3 : k ^ 3 = k * k * k := by ring
  have hk_cu : k ≤ k ^ 3 := by
    rw [hk3, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hk hk)
  have hnk_cu : n * k ≤ k ^ 3 := (Nat.mul_le_mul_right k hnk).trans
    (by rw [hk3]; exact Nat.le_mul_of_pos_right _ hk)
  have hnnk_cu : n * n * k ≤ k ^ 3 := by
    rw [hk3]; exact Nat.mul_le_mul_right k (Nat.mul_le_mul hnk hnk)
  have hcnk : c * n * k ≤ c * k ^ 3 := by rw [mul_assoc]; exact Nat.mul_le_mul_left c hnk_cu
  have hcnnk : c * n * n * k ≤ c * k ^ 3 := by
    rw [mul_assoc c n n, mul_assoc c (n * n) k]; exact Nat.mul_le_mul_left c hnnk_cu
  have hcn : c * n ≤ c * k ^ 3 := Nat.mul_le_mul_left c (hnk.trans hk_cu)
  refine ⟨h1, hnk.trans hk_cu, hk_cu, hnk_cu, by nlinarith, hnnk_cu,
    Nat.le_mul_of_pos_right c h1, hcnk, ?_⟩
  calc n * (2 * (c * n * k + c) + k) = 2 * (c * n * n * k) + 2 * (c * n) + n * k := by ring
    _ ≤ 2 * (c * k ^ 3) + 2 * (c * k ^ 3) + k ^ 3 := by omega
    _ = (4 * c + 1) * k ^ 3 := by ring

private lemma scaled_init_props {n k c : ℕ} (hn : 0 < n) (hk : 1 ≤ k) {Q₀ : Fin n → Fin k → ℚ}
    (hQ₀ : IsBitBoundedRat c Q₀) (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) :
    let N := ratBasisDenomLCM Q₀; let B₀ := (N : ℝ) • ratBasisToReal Q₀
    0 < N ∧ N < 2 ^ (c * n * k) ∧ (N : ℝ) ≠ 0 ∧ IsBitBoundedInt (c * n * k + c) B₀ ∧
      LinearIndependent ℝ B₀ ∧ (n : ℝ) ≤ (2 : ℝ) ^ k ∧
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun s ↦ ‖B₀ s‖ ^ 2) <
        (2 : ℝ) ^ (2 * (c * n * k + c) + k - 1) := by
  have hNp := ratBasisDenomLCM_pos Q₀; have hN_ne : (ratBasisDenomLCM Q₀ : ℝ) ≠ 0 := by positivity
  have hB₀_int := isBitBoundedInt_ratBasisDenomLCM_smul_of_eq hQ₀ (ratBasisToReal_apply Q₀)
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ k :=
    by exact_mod_cast (rank_le_dim_of_linearIndependent hli).trans (Nat.lt_two_pow_self (n := k)).le
  exact ⟨hNp, ratBasisDenomLCM_lt_two_pow_of_isBitBoundedRat hQ₀ hn hk, hN_ne, hB₀_int,
    (linearIndependent_smul_iff hN_ne _).mpr hli, hn_lt,
    (Finset.sup'_lt_iff _).mpr fun s _ ↦ norm_sq_lt_two_pow_of_isBitBoundedInt hB₀_int hk s⟩

private lemma isIntBasis_lllReducePair {n k : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : IsIntBasis B) (i j : Fin n) : IsIntBasis (lllReducePair B i j) := fun s r ↦ by
  by_cases hsi : s = i
  · subst hsi; obtain ⟨zs, hzs⟩ := hB s r; obtain ⟨zj, hzj⟩ := hB j r
    refine ⟨zs - nearestInt (gsoMu B s j) * zj, ?_⟩
    rw [lllReducePair_apply_same, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hzs, hzj]
    push_cast; rfl
  · rw [lllReducePair_apply_ne B i j hsi]; exact hB s r

private lemma linearIndependent_lllReducePair {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : Fin n → E} (hB : LinearIndependent ℝ B) {i j : Fin n}
    (hji : j ≠ i) : LinearIndependent ℝ (lllReducePair B i j) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc s ↦ ?_
  let q : ℝ := nearestInt (gsoMu B i j)
  let c' : Fin n → ℝ := fun r ↦ c r - if r = j then c i * q else 0
  have hupd : ∑ r : Fin n, c r • lllReducePair B i j r =
      (∑ r : Fin n, c r • B r) - (c i * q) • B j := by
    calc ∑ r : Fin n, c r • lllReducePair B i j r
        = ∑ r : Fin n, (c r • B r - if r = i then (c i * q) • B j else 0) :=
          Finset.sum_congr rfl fun r _ ↦ by
            by_cases hri : r = i
            · subst hri; simp [lllReducePair_apply_same, q, smul_sub, smul_smul]
            · simp [hri]
      _ = (∑ r : Fin n, c r • B r) - (c i * q) • B j := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i,
            ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ i))]
  have hsum : ∑ r : Fin n, c' r • B r = 0 := by
    have hsub : ∑ r : Fin n, c' r • B r = (∑ r : Fin n, c r • B r) - (c i * q) • B j := by
      simp_rw [c', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq' Finset.univ j, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ j))]
    rw [hsub, ← hupd, hc]
  have hc' := Fintype.linearIndependent_iff.mp hB c' hsum
  have hci : c i = 0 := by simpa [c', hji.symm] using hc' i
  by_cases hsm : s = j
  · subst hsm; simpa [c', hci] using hc' s
  · simpa [c', hsm] using hc' s

private lemma gramDetPrefix_lt_two_pow {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hn : 0 < n)
    (hk : 1 ≤ k) {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) {A : Matrix (Fin k) (Fin n) ℤ}
    (hA_li : LinearIndependent ℝ A.colVec)
    (hgso : gsoVec A.colVec =
      gsoVec (lllTrace (δ : ℝ) ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q₀) t).basis)
    (m : ℕ) (hm : m ≤ n) : gramDetPrefix A m hm < 2 ^ (n * (2 * (c * n * k + c) + k)) := by
  obtain ⟨_, _, _, _, hB₀_li, _, hsup_lt⟩ := scaled_init_props hn hk hQ₀ hli
  have hfac_lt : ∀ s : Fin n, ‖gsoVec A.colVec s‖ ^ 2 < (2 : ℝ) ^ (2 * (c * n * k + c) + k) :=
    fun s ↦ hgso ▸ (gsoVec_lllTrace_norm_sq_le_sup hδ hn hB₀_li t s).trans_lt
      (hsup_lt.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hreal : (gramDetPrefix A m hm : ℝ) < ((2 ^ (n * (2 * (c * n * k + c) + k)) : ℕ) : ℝ) := by
    rw [gramDetPrefix_cast_real hA_li m hm, Nat.cast_pow, Nat.cast_ofNat]
    have hprod_le : ∀ (d : ℕ) (f : Fin d → ℝ), (∀ s, 0 ≤ f s) →
        (∀ s, f s < (2 : ℝ) ^ (2 * (c * n * k + c) + k)) →
        ∏ s : Fin d, f s ≤ (2 : ℝ) ^ (d * (2 * (c * n * k + c) + k)) := fun d f hf0 hf ↦
      (Finset.prod_le_prod₀ (fun _ _ ↦ hf0 _) fun s _ ↦ (hf s).le).trans_eq
        (by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm])
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa using one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by positivity)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
      rw [Fin.prod_univ_castSucc]
      have hprod1 := hprod_le d (fun s ↦ ‖gsoVec A.colVec (Fin.castLE hm s.castSucc)‖ ^ 2)
        (fun _ ↦ sq_nonneg _) fun s ↦ hfac_lt _
      have h1 := mul_lt_mul_of_nonneg_of_pos (hfac_lt (Fin.castLE hm (Fin.last d))) hprod1
        (sq_nonneg _) (pow_pos (by norm_num) _)
      rw [mul_comm, ← pow_add, show 2 * (c * n * k + c) + k + d * (2 * (c * n * k + c) + k) =
        (d + 1) * (2 * (c * n * k + c) + k) by ring] at h1
      exact h1.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hm))
  exact Nat.cast_lt.mp hreal

private lemma ratBitSize_state_bounds {n k c bB : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ Q : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (hliQ : LinearIndependent ℝ (ratBasisToReal Q))
    (t : ℕ) (hInt : IsIntBasis ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q))
    (hgso : gsoVec (ratBasisToReal Q) = gsoVec (ratBasisToReal (lllRatTrace δ Q₀ t).basis))
    (hnorm : ∀ j : Fin n, ‖((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q) j‖ < (2 : ℝ) ^ bB) :
    let bN := c * n * k; let bG := n * (2 * (c * n * k + c) + k)
    StateBitBounds Q (bB + bN) (bB + bN + 2 * bG) (2 * bB + 2 * bG)
      (2 * bB + 2 * bN + 2 * bG) (2 * bB + 2 * bN + 4 * bG) := by
  intro bN bG; let N := ratBasisDenomLCM Q₀; have hN_pos := ratBasisDenomLCM_pos Q₀
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  obtain ⟨A, hA_eq⟩ := exists_intMatrix_of_isIntBasis hInt
  have hA_li : LinearIndependent ℝ A.colVec := hA_eq ▸ (linearIndependent_smul_iff hN_ne _).mpr hliQ
  have hgso_A : gsoVec A.colVec =
      gsoVec (lllTrace (δ : ℝ) ((N : ℝ) • ratBasisToReal Q₀) t).basis := by
    have htr : ratBasisToReal (lllRatTrace δ Q₀ t).basis =
        (lllTrace (δ : ℝ) (ratBasisToReal Q₀) t).basis := by rw [lllTrace_ratBasisToReal]
    rw [hA_eq, gsoVec_smul, hgso, htr, ← gsoVec_smul (c := (N : ℝ)), ← lllTrace_basis_smul hN_ne]
  have hN_lt : ∀ {n0 : ℕ}, 0 < n0 → n0 = n → N < 2 ^ bN := fun hn0 hne ↦ by
    subst hne; exact ratBasisDenomLCM_lt_two_pow_of_isBitBoundedRat hQ₀ hn0 hk
  have hbG_lt : ∀ (hn : 0 < n) (m : ℕ) (hm : m ≤ n), gramDetPrefix A m hm < 2 ^ bG :=
    fun hn m hm ↦ gramDetPrefix_lt_two_pow hδ hn hk hQ₀ hli t hA_li hgso_A m hm
  have hA_norm : ∀ j : Fin n, ‖A.colVec j‖ < (2 : ℝ) ^ bB := fun j ↦ hA_eq ▸ hnorm j
  have hgso_mul : ∀ j r, (N : ℝ) * (lllRatGso Q j r : ℝ) = gsoVec A.colVec j r := fun j r ↦ by
    have h1 := congrArg (fun v : Fin n → EuclideanSpace ℝ (Fin k) ↦ v j r)
      (show (N : ℝ) • ratBasisToReal (lllRatGso Q) = gsoVec A.colVec by
        rw [hA_eq, gsoVec_smul, ratBasisToReal_lllRatGso])
    simpa only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ratBasisToReal_apply] using h1
  have hgso_eq : ∀ j r, ((N * gramDetPrefix A j.1 j.2.le : ℕ) : ℝ) * (lllRatGso Q j r : ℝ) =
      ((gramDetPrefix A j.1 j.2.le : ℝ) • gsoVec A.colVec j) r := fun j r ↦ by
    rw [Nat.cast_mul, mul_comm (N : ℝ), mul_assoc, hgso_mul j r]; rfl
  have hgso_int : ∀ j r, ∃ z : ℤ, ((N * gramDetPrefix A j.1 j.2.le : ℕ) : ℝ) *
      (lllRatGso Q j r : ℝ) = (z : ℝ) := fun j r ↦ by
    obtain ⟨z, hz⟩ := gramDetPrefix_smul_gsoVec_int hA_li j r; exact ⟨z, (hgso_eq j r).trans hz⟩
  have hgso_norm : ∀ j : Fin n, ‖WithLp.toLp 2 (fun r ↦
      ((N * gramDetPrefix A j.1 j.2.le : ℕ) : ℝ) * (lllRatGso Q j r : ℝ))‖ <
      (2 : ℝ) ^ (bG + bB) := fun j ↦ by
    have hvec : (WithLp.toLp 2 fun r ↦ ((N * gramDetPrefix A j.1 j.2.le : ℕ) : ℝ) *
        (lllRatGso Q j r : ℝ)) = (gramDetPrefix A j.1 j.2.le : ℝ) • gsoVec A.colVec j := by
      ext r; exact hgso_eq j r
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), pow_add]
    exact mul_lt_mul'' (by exact_mod_cast hbG_lt (Fin.pos j) j.1 j.2.le)
      ((norm_gsoVec_le_norm A.colVec j).trans_lt (hA_norm j)) (Nat.cast_nonneg _) (norm_nonneg _)
  have hQ_int : ∀ j r, ∃ z : ℤ, (N : ℝ) * (Q j r : ℝ) = (z : ℝ) := fun j r ↦
    ⟨A r j, by have h := congrFun hA_eq j; exact (congrArg (· r) h).symm⟩
  have hQ_norm : ∀ j : Fin n, ‖WithLp.toLp 2 (fun r ↦ (N : ℝ) * (Q j r : ℝ))‖ < (2 : ℝ) ^ bB :=
    fun j ↦ by
      have hvec : (WithLp.toLp 2 fun r ↦ (N : ℝ) * (Q j r : ℝ)) = A.colVec j := by
        ext r; rw [hA_eq, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ratBasisToReal_apply]
      rw [hvec]; exact hA_norm j
  refine ⟨fun j r ↦ (ratBitSize_le_of_mul_coord_and_norm_lt hN_pos (hN_lt (Fin.pos j) rfl)
      (hQ_int j r) r (by rw [hA_eq, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        ratBasisToReal_apply]) (hA_norm j)).2.2,
    fun j r ↦ ((ratBitSize_le_of_mul_coord_and_norm_lt
      (Nat.mul_pos hN_pos (gramDetPrefix_pos hA_li j.1 j.2.le))
      (mul_lt_two_pow (hN_lt (Fin.pos j) rfl) (hbG_lt (Fin.pos j) j.1 j.2.le)) (hgso_int j r) r
      rfl (hgso_norm j)).2.2).trans (by omega),
    fun i p hp r ↦ ?_, fun i j ↦ ?_, fun i j m hm ↦ ?_, fun j m hm ↦ ?_⟩
  · have hp_le : p ≤ n := hp.trans i.2.le
    let w : EuclideanSpace ℝ (Fin k) := ∑ s : Fin p,
      gsoMu A.colVec i (Fin.castLE hp_le s) • gsoVec A.colVec (Fin.castLE hp_le s)
    have hw_eq : (N : ℝ) * (lllRatGsoPartial Q i p hp r : ℝ) = (A.colVec i - w) r := by
      rw [lllRatGsoPartial_cast, mul_sub, PiLp.sub_apply, Finset.mul_sum]; congr 1
      · rw [hA_eq, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ratBasisToReal_apply]
      · simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, w]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [lllRatMu_cast, ← gsoMu_smul hN_ne (ratBasisToReal Q), ← hA_eq,
          mul_left_comm (N : ℝ), hgso_mul]; rfl
    have hw_mem : w ∈ Submodule.span ℝ (Set.range fun s : Fin p ↦ A.colVec (Fin.castLE hp_le s)) :=
      by rw [← span_gsoVec_eq_span_cols A (hp.trans_lt i.2)]
         exact Submodule.sum_mem _ fun s _ ↦
           Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hp_le s, s.2, rfl⟩)
    have hperp_gso : ∀ s : Fin n, s.1 < p → inner ℝ (gsoVec A.colVec s) (A.colVec i - w) = 0 := by
      intro s hs; rw [inner_sub_right, inner_sum]
      have h1 : inner ℝ (gsoVec A.colVec s) (A.colVec i) =
          gsoMu A.colVec i s * ‖gsoVec A.colVec s‖ ^ 2 := by
        rw [gsoMu_def, real_inner_comm, div_mul_cancel₀ _ (gsoVec_norm_sq_pos hA_li s).ne']
      rw [h1, Finset.sum_eq_single ⟨s.1, hs⟩]
      · rw [inner_smul_right, show Fin.castLE hp_le ⟨s.1, hs⟩ = s from Fin.ext rfl,
          real_inner_self_eq_norm_sq, sub_self]
      · intro t' _ hts; rw [inner_smul_right, gsoVec_orthogonal A.colVec (fun heq ↦
          hts (Fin.ext (by simpa using congrArg Fin.val heq.symm))), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hw_orth : ∀ q : Fin p, inner ℝ (A.colVec (Fin.castLE hp_le q)) (A.colVec i - w) = 0 := by
      intro q; have hmem : A.colVec (Fin.castLE hp_le q) ∈
          Submodule.span ℝ (gsoVec A.colVec '' {s : Fin n | s.1 < p}) := by
        rw [span_gsoVec_eq_span_cols A (hp.trans_lt i.2)]; exact Submodule.subset_span ⟨q, rfl⟩
      refine Submodule.span_induction (fun _ ⟨s, hs, hx⟩ ↦ hx ▸ hperp_gso s hs) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hmem
    have hint_p : ∃ z : ℤ, ((N * gramDetPrefix A p hp_le : ℕ) : ℝ) *
        (lllRatGsoPartial Q i p hp r : ℝ) = (z : ℝ) := by
      obtain ⟨zw, hzw⟩ := gramDetPrefix_smul_proj_int hA_li hp_le (fun q ↦ ⟨A q i, rfl⟩) hw_mem
        hw_orth r
      refine ⟨(gramDetPrefix A p hp_le : ℤ) * A r i - zw, ?_⟩
      rw [Nat.cast_mul, mul_comm (N : ℝ), mul_assoc, hw_eq, PiLp.sub_apply, mul_sub,
        show (gramDetPrefix A p hp_le : ℝ) * w.ofLp r = (zw : ℝ) from hzw, Matrix.colVec_apply]
      push_cast; ring
    have horth_w : inner ℝ (A.colVec i - w) w = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun s _ ↦ by
        rw [inner_smul_right, real_inner_comm, hperp_gso _ s.2, mul_zero]
    have hnorm_uw : ‖(gramDetPrefix A p hp_le : ℝ) • (A.colVec i - w)‖ < (2 : ℝ) ^ (bG + bB) := by
      have hsq : ‖A.colVec i‖ ^ 2 = ‖A.colVec i - w‖ ^ 2 + ‖w‖ ^ 2 := by
        conv_lhs => rw [← sub_add_cancel (A.colVec i) w]
        rw [norm_add_sq_real, horth_w, mul_zero, add_zero]
      have hle : ‖A.colVec i - w‖ ≤ ‖A.colVec i‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖w‖])
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), pow_add]
      exact mul_lt_mul'' (by exact_mod_cast hbG_lt (Fin.pos i) p hp_le)
        (hle.trans_lt (hA_norm i)) (Nat.cast_nonneg _) (norm_nonneg _)
    exact ((ratBitSize_le_of_mul_coord_and_norm_lt
      (Nat.mul_pos hN_pos (gramDetPrefix_pos hA_li p hp_le))
      (mul_lt_two_pow (hN_lt (Fin.pos i) rfl) (hbG_lt (Fin.pos i) p hp_le)) hint_p r
      (by rw [Nat.cast_mul, mul_comm (N : ℝ), mul_assoc, hw_eq]; rfl) hnorm_uw).2.2).trans
      (by omega)
  · have hmu_eq : (lllRatMu Q i j : ℝ) = gsoMu A.colVec i j := by
      rw [lllRatMu_cast, hA_eq, gsoMu_smul hN_ne]
    have hrb : (gramDetPrefix A (j.1 + 1) (Nat.succ_le_of_lt j.2) : ℝ) * |(lllRatMu Q i j : ℝ)| <
        (2 : ℝ) ^ (2 * bB + bG) := by
      rw [hmu_eq, gsoMu_eq_projectionCoeff, ← abs_of_nonneg
        (Nat.cast_nonneg (gramDetPrefix A (j.1 + 1) (Nat.succ_le_of_lt j.2)) : (0 : ℝ) ≤ _),
        ← abs_mul, (gramDetPrefix_succ_mul_projectionCoeff_int hA_li (fun r ↦ ⟨A r i, rfl⟩) j).1]
      refine (abs_real_inner_le_norm _ _).trans_lt ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
        show 2 * bB + bG = bB + (bG + bB) by omega, pow_add, pow_add]
      exact mul_lt_mul'' (hA_norm i) (mul_lt_mul'' (by exact_mod_cast hbG_lt (Fin.pos j) j.1 j.2.le)
        ((norm_gsoVec_le_norm A.colVec j).trans_lt (hA_norm j))
        (Nat.cast_nonneg _) (norm_nonneg _)) (norm_nonneg _) (by positivity)
    exact ((ratBitSize_le_of_mul_int_and_real_bound (gramDetPrefix_pos hA_li (j.1 + 1)
      (Nat.succ_le_of_lt j.2)) (hbG_lt (Fin.pos j) (j.1 + 1) (Nat.succ_le_of_lt j.2))
      (hmu_eq ▸ gramDetPrefix_succ_mul_gsoMu_int hA_li i j) hrb).2.2).trans (by omega)
  · exact (ratBitSize_ratDotPartial_le hN_pos
      (Nat.mul_pos hN_pos (gramDetPrefix_pos hA_li j.1 j.2.le)) (hN_lt (Fin.pos i) rfl)
      (mul_lt_two_pow (hN_lt (Fin.pos j) rfl) (hbG_lt (Fin.pos j) j.1 j.2.le))
      (hQ_int i) (hgso_int j) (hQ_norm i) (hgso_norm j) m hm).trans (by omega)
  · exact (ratBitSize_ratDotPartial_le (Nat.mul_pos hN_pos (gramDetPrefix_pos hA_li j.1 j.2.le))
      (Nat.mul_pos hN_pos (gramDetPrefix_pos hA_li j.1 j.2.le))
      (mul_lt_two_pow (hN_lt (Fin.pos j) rfl) (hbG_lt (Fin.pos j) j.1 j.2.le))
      (mul_lt_two_pow (hN_lt (Fin.pos j) rfl) (hbG_lt (Fin.pos j) j.1 j.2.le))
      (hgso_int j) (hgso_int j) (hgso_norm j) (hgso_norm j) m hm).trans (by omega)

private lemma lllTrace_mu_init_lt {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hn : 0 < n) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (i q : Fin n) :
    |gsoMu (lllTrace (δ : ℝ) ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q₀) t).basis i q| <
      (2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k)) := by
  obtain ⟨_, _, _, hB₀_int, hB₀_li, _⟩ := scaled_init_props hn hk hQ₀ hli
  let B_t := (lllTrace (δ : ℝ) ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q₀) t).basis
  obtain ⟨A, hA⟩ := exists_intMatrix_of_isIntBasis (hB₀_int.isIntBasis.lllTrace (δ : ℝ) t)
  have hA_li : LinearIndependent ℝ A.colVec :=
    hA ▸ (linearIndependent_lllTrace_iff (δ : ℝ) t).mpr hB₀_li
  have hdet_lt : (gramDetPrefix A q.1 q.2.le : ℝ) < (2 : ℝ) ^ (n * (2 * (c * n * k + c) + k)) := by
    exact_mod_cast gramDetPrefix_lt_two_pow hδ hn hk hQ₀ hli t hA_li (by rw [hA]) q.1 q.2.le
  have hinv_le : (‖gsoVec A.colVec q‖ ^ 2)⁻¹ ≤ (gramDetPrefix A q.1 q.2.le : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ (gsoVec_norm_sq_pos hA_li q), ← gramDetPrefix_succ_cast_real hA_li q]
    exact_mod_cast gramDetPrefix_pos hA_li (q.1 + 1) (Nat.succ_le_of_lt q.2)
  have hcs_sq : gsoMu B_t i q ^ 2 ≤ ‖B_t i‖ ^ 2 * (‖gsoVec A.colVec q‖ ^ 2)⁻¹ := by
    rw [show B_t = A.colVec from hA.symm, gsoMu_def, div_pow, ← div_eq_mul_inv]
    have h2 : inner ℝ (A.colVec i) (gsoVec A.colVec q) ^ 2 ≤
        ‖A.colVec i‖ ^ 2 * ‖gsoVec A.colVec q‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have hpos := (gsoVec_norm_sq_pos hA_li q).ne'
    simpa [show (‖A.colVec i‖ ^ 2 * ‖gsoVec A.colVec q‖ ^ 2) / (‖gsoVec A.colVec q‖ ^ 2) ^ 2 =
      ‖A.colVec i‖ ^ 2 / ‖gsoVec A.colVec q‖ ^ 2 by field_simp [hpos]] using
      div_le_div_of_nonneg_right h2 (pow_nonneg (gsoVec_norm_sq_pos hA_li q).le 2)
  refine (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp ?_; rw [sq_abs]
  calc gsoMu B_t i q ^ 2 ≤ ‖B_t i‖ ^ 2 * (gramDetPrefix A q.1 q.2.le : ℝ) :=
        hcs_sq.trans (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _))
    _ < (2 : ℝ) ^ (2 * (c * n * k + c + k)) * (2 : ℝ) ^ (n * (2 * (c * n * k + c) + k)) :=
        mul_lt_mul'' (norm_lllTrace_ratBasisDenomLCM_smul_sq_lt hδ hn hk hQ₀ hli t i) hdet_lt
          (sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k))) ^ 2 := by
        rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma finset_Iio_card_succ_le {n : ℕ} (q : Fin n) : (Finset.Iio q).card + 1 ≤ n := by
  have hc := Finset.card_le_card fun s (hs : s ∈ Finset.Iio q) ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hs).ne, Finset.mem_univ s⟩
  have he := Finset.card_erase_add_one (Finset.mem_univ q); rw [Finset.card_fin] at he; omega

private lemma norm_lt_of_gsoMu_bound {n k c steps : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hn : 0 < n)
    (hk : 1 ≤ k) {Q₀ Q : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (i : Fin n) (hsteps : steps ≤ n)
    (hgso : gsoVec (ratBasisToReal Q) = gsoVec (ratBasisToReal (lllRatTrace δ Q₀ t).basis))
    (hother : ∀ j : Fin n, j ≠ i →
      ‖((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q) j‖ < (2 : ℝ) ^ (c * n * k + c + k))
    (hmu_sup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
      (fun q ↦ |gsoMu ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q) i q|) + 1 ≤
      (8 : ℝ) ^ steps * (2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k) + 1)) :
    ∀ j : Fin n, ‖((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q) j‖ <
      (2 : ℝ) ^ (k + 3 * n + 2 * (c * n * k + c + k) + n * (2 * (c * n * k + c) + k) + 1) := by
  let bB₀ := c * n * k + c + k; let bG := n * (2 * (c * n * k + c) + k)
  obtain ⟨_, _, hN_ne, _, _, hn_lt_pow, _⟩ := scaled_init_props hn hk hQ₀ hli
  let B := (ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q
  have hgso_norm_sq : ∀ s : Fin n, ‖gsoVec B s‖ ^ 2 < (2 : ℝ) ^ (2 * bB₀) := fun s ↦ by
    have htr : ratBasisToReal (lllRatTrace δ Q₀ t).basis =
        (lllTrace (δ : ℝ) (ratBasisToReal Q₀) t).basis := by rw [lllTrace_ratBasisToReal]
    rw [show gsoVec B = gsoVec (lllTrace (δ : ℝ) ((ratBasisDenomLCM Q₀ : ℝ) •
      ratBasisToReal Q₀) t).basis by
      dsimp only [B]; rw [gsoVec_smul, hgso, htr, ← gsoVec_smul, ← lllTrace_basis_smul hN_ne]]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_gsoVec_le_norm _ s) 2).trans_lt
      (norm_lllTrace_ratBasisDenomLCM_smul_sq_lt hδ hn hk hQ₀ hli t s)
  have hmu_lt : ∀ s : Fin n, |gsoMu B i s| < (2 : ℝ) ^ (3 * n + bB₀ + bG + 1) := fun s ↦ by
    have h8 : (8 : ℝ) ^ steps ≤ (2 : ℝ) ^ (3 * n) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc |gsoMu B i s| < |gsoMu B i s| + 1 := lt_add_one _
      _ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun q ↦ |gsoMu B i q|) + 1 :=
          add_le_add_left (Finset.le_sup' (fun q : Fin n ↦ |gsoMu B i q|) (Finset.mem_univ s)) 1
      _ ≤ (8 : ℝ) ^ steps * (2 : ℝ) ^ (bB₀ + bG + 1) := hmu_sup
      _ ≤ (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ (bB₀ + bG + 1) :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = (2 : ℝ) ^ (3 * n + bB₀ + bG + 1) := by rw [← pow_add]; congr 1; omega
  intro j; by_cases hji : j = i
  · subst hji; refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_eq_gsoVec_add_sum_gsoMu_sq B j]
    have hterm_lt : ∀ s : Fin n, gsoMu B j s ^ 2 * ‖gsoVec B s‖ ^ 2 <
        (2 : ℝ) ^ (2 * (3 * n + 2 * bB₀ + bG + 1)) := fun s ↦ by
      rw [← sq_abs (gsoMu B j s)]
      calc |gsoMu B j s| ^ 2 * ‖gsoVec B s‖ ^ 2
          < ((2 : ℝ) ^ (3 * n + bB₀ + bG + 1)) ^ 2 * (2 : ℝ) ^ (2 * bB₀) :=
            mul_lt_mul'' (pow_lt_pow_left₀ (hmu_lt s) (abs_nonneg _) (by decide : 2 ≠ 0))
              (hgso_norm_sq s) (sq_nonneg _) (sq_nonneg _)
        _ = (2 : ℝ) ^ (2 * (3 * n + 2 * bB₀ + bG + 1)) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
    have hfirst_lt : ‖gsoVec B j‖ ^ 2 < (2 : ℝ) ^ (2 * (3 * n + 2 * bB₀ + bG + 1)) :=
      (hgso_norm_sq j).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    calc ‖gsoVec B j‖ ^ 2 + ∑ s ∈ Finset.Iio j, gsoMu B j s ^ 2 * ‖gsoVec B s‖ ^ 2
        < (((Finset.Iio j).card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (3 * n + 2 * bB₀ + bG + 1)) := by
          have hsum_lt : ‖gsoVec B j‖ ^ 2 + ∑ s ∈ Finset.Iio j, gsoMu B j s ^ 2 * ‖gsoVec B s‖ ^ 2 <
              (2 : ℝ) ^ (2 * (3 * n + 2 * bB₀ + bG + 1)) +
              ∑ _s ∈ Finset.Iio j, (2 : ℝ) ^ (2 * (3 * n + 2 * bB₀ + bG + 1)) := by
            rcases (Finset.Iio j).eq_empty_or_nonempty with hemp | hne
            · simpa [hemp] using hfirst_lt
            · exact add_lt_add hfirst_lt (Finset.sum_lt_sum_of_nonempty hne fun s _ ↦ hterm_lt s)
          rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt; push_cast; linarith
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * (3 * n + 2 * bB₀ + bG + 1)) :=
          mul_le_mul_of_nonneg_right ((by exact_mod_cast finset_Iio_card_succ_le j :
            (((Finset.Iio j).card + 1 : ℕ) : ℝ) ≤ n).trans hn_lt_pow) (by positivity)
      _ ≤ ((2 : ℝ) ^ (k + 3 * n + 2 * bB₀ + bG + 1)) ^ 2 := by
          rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact (hother j hji).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

private lemma lllTrace_scaled_setup {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hn : 0 < n) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) :
    let N := ratBasisDenomLCM Q₀; let B_t := (N : ℝ) • ratBasisToReal (lllRatTrace δ Q₀ t).basis
    (N : ℝ) ≠ 0 ∧ B_t = (lllTrace (δ : ℝ) ((N : ℝ) • ratBasisToReal Q₀) t).basis ∧
      IsIntBasis B_t ∧ LinearIndependent ℝ B_t ∧
      (∀ q : Fin n, ‖B_t q‖ < (2 : ℝ) ^ (c * n * k + c + k)) ∧
      IsPrefixLLLReduced (δ : ℝ) B_t (lllRatTrace δ Q₀ t).idx := by
  intro N B_t; obtain ⟨_, _, hN_ne, hB₀_int, hB₀_li, _⟩ := scaled_init_props hn hk hQ₀ hli
  have hB_t_eq : B_t = (lllTrace (δ : ℝ) ((N : ℝ) • ratBasisToReal Q₀) t).basis := by
    rw [lllTrace_basis_smul hN_ne, lllTrace_ratBasisToReal]
  have hnorm : ∀ q : Fin n, ‖B_t q‖ < (2 : ℝ) ^ (c * n * k + c + k) := fun q ↦ by
    rw [hB_t_eq]; exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [← pow_mul, mul_comm _ 2]
      exact norm_lllTrace_ratBasisDenomLCM_smul_sq_lt hδ hn hk hQ₀ hli t q
  have hpref : IsPrefixLLLReduced (δ : ℝ) B_t (lllRatTrace δ Q₀ t).idx := by
    have hidx : (lllTrace (δ : ℝ) ((N : ℝ) • ratBasisToReal Q₀) t).idx =
        (lllRatTrace δ Q₀ t).idx := by rw [lllTrace_idx_smul hN_ne, lllTrace_ratBasisToReal]
    rw [hB_t_eq, ← hidx]; exact isPrefixLLLReduced_lllTrace (δ : ℝ) _ t
  exact ⟨hN_ne, hB_t_eq, hB_t_eq ▸ hB₀_int.isIntBasis.lllTrace (δ : ℝ) t,
    hB_t_eq ▸ (linearIndependent_lllTrace_iff (δ : ℝ) t).mpr hB₀_li, hnorm, hpref⟩

private lemma lllTrace_mu_sup_init_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hn : 0 < n)
    (hk : 1 ≤ k) {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (i : Fin n) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
        (fun q ↦ |gsoMu ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal (lllRatTrace δ Q₀ t).basis)
          i q|) + 1 ≤
      (2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k) + 1) := by
  have hB_t_eq := (lllTrace_scaled_setup hδ hn hk hQ₀ hli t).2.1
  have h1 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
      (fun q ↦ |gsoMu ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal (lllRatTrace δ Q₀ t).basis)
        i q|) ≤ (2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k)) :=
    Finset.sup'_le _ _ fun q _ ↦ by
      rw [hB_t_eq]; exact (lllTrace_mu_init_lt hδ hn hk hQ₀ hli t i q).le
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k)) :=
    one_le_pow₀ (by norm_num)
  rw [pow_succ]; linarith

private lemma cube_M0_le {n k c : ℕ} (hnk : n ≤ k) (hk : 1 ≤ k) :
    2 * (k + 3 * n + 2 * (c * n * k + c + k) + n * (2 * (c * n * k + c) + k) + 1) +
      2 * (c * n * k) + 4 * (n * (2 * (c * n * k + c) + k)) ≤ (34 * c + 20) * k ^ 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := cube_poly_bounds hnk hk (c := c); linarith

private lemma ratBitSize_reduceFrom_bounds {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ)
    (hlt : (lllRatTrace δ Q₀ t).idx < n) (m : ℕ) (hm : m ≤ (lllRatTrace δ Q₀ t).idx) :
    let Q := lllRatReduceFrom (lllRatTrace δ Q₀ t).basis ⟨(lllRatTrace δ Q₀ t).idx, hlt⟩ m hm
    let bN := c * n * k; let bB₀ := c * n * k + c + k; let bG := n * (2 * (c * n * k + c) + k)
    let bB := k + 3 * n + 2 * bB₀ + bG + 1
    StateBitBounds Q (bB + bN) (bB + bN + 2 * bG) (2 * bB + 2 * bG)
      (2 * bB + 2 * bN + 2 * bG) (2 * bB + 2 * bN + 4 * bG) := by
  intro Q bN bB₀ bG bB; have hn : 0 < n := Nat.zero_lt_of_lt hlt
  let i : Fin n := ⟨(lllRatTrace δ Q₀ t).idx, hlt⟩; let Q_t := (lllRatTrace δ Q₀ t).basis
  let N := ratBasisDenomLCM Q₀
  obtain ⟨hN_ne, _, hB_t_int, hB_t_li, hnorm_t, hpref⟩ := lllTrace_scaled_setup hδ hn hk hQ₀ hli t
  let B_t := (N : ℝ) • ratBasisToReal Q_t
  have hQ_eq : (N : ℝ) • ratBasisToReal Q = lllReduceFrom B_t i m hm := by
    rw [ratBasisToReal_lllRatReduceFrom, lllReduceFrom_smul hN_ne]
  have hred_inv : ∀ (m : ℕ) (hm : m ≤ i.1) (B : Fin n → EuclideanSpace ℝ (Fin k)),
      IsIntBasis B → LinearIndependent ℝ B → (∀ j ≠ i, ‖B j‖ < (2 : ℝ) ^ bB₀) →
      IsIntBasis (lllReduceFrom B i m hm) ∧ LinearIndependent ℝ (lllReduceFrom B i m hm) ∧
        ∀ j ≠ i, ‖lllReduceFrom B i m hm j‖ < (2 : ℝ) ^ bB₀ := fun m hm ↦ by
    induction m with | zero => exact fun B hI hL hO ↦ ⟨hI, hL, hO⟩ | succ m' ih =>
      intro B hI hL hO
      let k' : Fin n := ⟨m', (Nat.lt_of_lt_of_le (Nat.lt_succ_self m') hm).trans i.2⟩
      exact ih (Nat.le_of_succ_le hm) _ (isIntBasis_lllReducePair hI i k')
        (linearIndependent_lllReducePair hL (Fin.ne_of_val_ne (by dsimp [k']; omega))) fun j hj ↦ by
          rw [lllReducePair_apply_ne B i k' hj]; exact hO j hj
  obtain ⟨hB_int, hB_li, hother⟩ := hred_inv m hm B_t hB_t_int hB_t_li fun j _ ↦ hnorm_t j
  have hQ_li : LinearIndependent ℝ (ratBasisToReal Q) :=
    (linearIndependent_smul_iff hN_ne _).mp (hQ_eq ▸ hB_li)
  have hgso_Q : gsoVec (ratBasisToReal Q) = gsoVec (ratBasisToReal Q_t) := by
    rw [ratBasisToReal_lllRatReduceFrom, gsoVec_lllReduceFrom]
  have hmu_sup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
      (fun q ↦ |gsoMu ((N : ℝ) • ratBasisToReal Q) i q|) + 1 ≤
      (8 : ℝ) ^ m * (2 : ℝ) ^ (bB₀ + bG + 1) := by
    have hstep : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
        (fun q ↦ |gsoMu ((N : ℝ) • ratBasisToReal Q) i q|) ≤
        (8 : ℝ) ^ m * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
          (fun q ↦ |gsoMu B_t i q|) + 1) - 1 := Finset.sup'_le _ _ fun s _ ↦ by
      have h1 := abs_gsoMu_lllReduceFrom_add_one_le i hpref m hm s; rw [← hQ_eq] at h1; linarith
    exact (show _ ≤ (8 : ℝ) ^ m * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
        (fun q ↦ |gsoMu B_t i q|) + 1) by linarith).trans
      (mul_le_mul_of_nonneg_left (lllTrace_mu_sup_init_le hδ hn hk hQ₀ hli t i) (by positivity))
  exact ratBitSize_state_bounds hδ hk hQ₀ hli hQ_li t (hQ_eq ▸ hB_int) hgso_Q
    (norm_lt_of_gsoMu_bound hδ hn hk hQ₀ hli t i (hm.trans hlt.le) hgso_Q (hQ_eq ▸ hother) hmu_sup)

/-- For rational `(δ : ℝ) ≤ 1`, `1 ≤ k`, and a `c`-bit rational table `Q₀ : Fin n → Fin k → ℚ`
with `ℝ`-linearly independent `ratBasisToReal Q₀`, every entry of
`lllRatGso (lllRatTrace δ Q₀ t).basis` has bit-size at most `(11 * c + 4) * k ^ 3`. -/
theorem ratBitSize_lllRatGso_lllRatTrace_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (j : Fin n) (r : Fin k) :
    ratBitSize (lllRatGso (lllRatTrace δ Q₀ t).basis j r) ≤ (11 * c + 4) * k ^ 3 := by
  obtain ⟨_, _, hB_t_int, hB_t_li, hnorm, _⟩ := lllTrace_scaled_setup hδ (Fin.pos j) hk hQ₀ hli t
  have hQ_t_li : LinearIndependent ℝ (ratBasisToReal (lllRatTrace δ Q₀ t).basis) :=
    (linearIndependent_smul_iff
      (Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q₀).ne') _).mp hB_t_li
  have hb := (ratBitSize_state_bounds hδ hk hQ₀ hli hQ_t_li t hB_t_int rfl hnorm).2.1 j r
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ :=
    cube_poly_bounds (rank_le_dim_of_linearIndependent hli) hk (c := c)
  linarith

/-- For rational `(δ : ℝ) ≤ 1`, `1 ≤ k`, a `c`-bit rational table `Q₀` with `ℝ`-linearly
independent `ratBasisToReal Q₀`, and an active index `(lllRatTrace δ Q₀ t).idx < n`, every
intermediate entry visited during `lllRatReduceFrom` (`m ≤ idx`) has bit-size at most
`(9 * c + 8) * k ^ 3`. -/
theorem ratBitSize_lllRatReduceFrom_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ)
    (hlt : (lllRatTrace δ Q₀ t).idx < n) (m : ℕ) (hm : m ≤ (lllRatTrace δ Q₀ t).idx)
    (j : Fin n) (r : Fin k) :
    ratBitSize (lllRatReduceFrom (lllRatTrace δ Q₀ t).basis
      ⟨(lllRatTrace δ Q₀ t).idx, hlt⟩ m hm j r) ≤ (9 * c + 8) * k ^ 3 := by
  have hb := (ratBitSize_reduceFrom_bounds hδ hk hQ₀ hli t hlt m hm).1 j r
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ :=
    cube_poly_bounds (rank_le_dim_of_linearIndependent hli) hk (c := c)
  linarith

/-- For rational `(δ : ℝ) ≤ 1`, `1 ≤ k`, a `c`-bit rational table `Q₀` with `ℝ`-linearly
independent `ratBasisToReal Q₀`, and `(lllRatTrace δ Q₀ t).idx < n`, every Gram–Schmidt
coefficient `lllRatMu` visited during `lllRatReduceFrom` (`m ≤ idx`) has bit-size at most
`(24 * c + 18) * k ^ 3`. -/
theorem ratBitSize_lllRatMu_lllRatReduceFrom_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1)
    (hk : 1 ≤ k) {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ)
    (hlt : (lllRatTrace δ Q₀ t).idx < n) (m : ℕ) (hm : m ≤ (lllRatTrace δ Q₀ t).idx)
    (j s : Fin n) :
    ratBitSize (lllRatMu (lllRatReduceFrom (lllRatTrace δ Q₀ t).basis
      ⟨(lllRatTrace δ Q₀ t).idx, hlt⟩ m hm) j s) ≤ (24 * c + 18) * k ^ 3 := by
  have hb := (ratBitSize_reduceFrom_bounds hδ hk hQ₀ hli t hlt m hm).2.2.2.1 j s
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ :=
    cube_poly_bounds (rank_le_dim_of_linearIndependent hli) hk (c := c)
  linarith

/-- For rational `(δ : ℝ) ≤ 1`, `1 ≤ k`, a `c`-bit rational table `Q₀` with `ℝ`-linearly
independent `ratBasisToReal Q₀`, and `1 ≤ (lllRatTrace δ Q₀ t).idx < n`, the LHS expression in
`lllRatOrderingBool` after `lllRatReduceStep` has bit-size at most
`2 * ratBitSize δ + (140 * c + 96) * k ^ 3`. -/
theorem ratBitSize_lllRatOrdering_lhs_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ)
    (hi : 1 ≤ (lllRatTrace δ Q₀ t).idx) (hlt : (lllRatTrace δ Q₀ t).idx < n) :
    let i : Fin n := ⟨(lllRatTrace δ Q₀ t).idx, hlt⟩
    let iprev : Fin n :=
      ⟨i.1 - 1, (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi) Nat.zero_lt_one).trans i.2⟩
    let Q' := lllRatReduceStep (lllRatTrace δ Q₀ t).basis i; let G' := lllRatGso Q'
    ratBitSize ((δ - (ratDot (Q' i) (G' iprev) / ratDot (G' iprev) (G' iprev)) ^ 2) *
      ratDot (G' iprev) (G' iprev)) ≤ 2 * ratBitSize δ + (140 * c + 96) * k ^ 3 := by
  intro i iprev Q' G'; have hb := ratBitSize_reduceFrom_bounds hδ hk hQ₀ hli t hlt i.1 le_rfl
  have hmu : ratDot (Q' i) (G' iprev) / ratDot (G' iprev) (G' iprev) = lllRatMu Q' i iprev := rfl
  have hb_mu : ratBitSize (lllRatMu Q' i iprev) ≤
      2 * (k + 3 * n + 2 * (c * n * k + c + k) + n * (2 * (c * n * k + c) + k) + 1) +
        2 * (n * (2 * (c * n * k + c) + k)) := hb.2.2.2.1 i iprev
  have hb_dot : ratBitSize (ratDot (G' iprev) (G' iprev)) ≤
      2 * (k + 3 * n + 2 * (c * n * k + c + k) + n * (2 * (c * n * k + c) + k) + 1) +
        2 * (c * n * k) + 4 * (n * (2 * (c * n * k + c) + k)) := by
    rw [← ratDotPartial_self]; exact hb.2.2.2.2.2 iprev k le_rfl
  have hsq : ratBitSize (lllRatMu Q' i iprev ^ 2) ≤ 2 * ratBitSize (lllRatMu Q' i iprev) := by
    rw [sq]; exact (ratBitSize_mul_le _ _).trans_eq (two_mul _).symm
  have hsub := ratBitSize_sub_le δ (lllRatMu Q' i iprev ^ 2)
  have hmul := ratBitSize_mul_le (δ - lllRatMu Q' i iprev ^ 2) (ratDot (G' iprev) (G' iprev))
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ :=
    cube_poly_bounds (rank_le_dim_of_linearIndependent hli) hk (c := c)
  rw [hmu]
  have h1 : ratBitSize (lllRatMu Q' i iprev) ≤ (24 * c + 18) * k ^ 3 := by linarith
  have h2 : ratBitSize (ratDot (G' iprev) (G' iprev)) ≤ (34 * c + 20) * k ^ 3 := by linarith
  linarith

end IntermediateBitBounds

section ComplexityBounds

/-- Number of elementary rational operations in `ratDot` on dimension `k`. -/
def ratDotArithOps (k : ℕ) : ℕ := 2 * k

theorem ratDotArithOps_def (k : ℕ) : ratDotArithOps k = 2 * k := rfl

/-- Number of elementary rational operations in `lllRatGso` on `n` vectors in `ℚ^k`. -/
def lllRatGsoArithOps (n k : ℕ) : ℕ := ∑ m ∈ Finset.range n, (m * (6 * k + 1) + k)

theorem lllRatGsoArithOps_def (n k : ℕ) :
    lllRatGsoArithOps n k = ∑ m ∈ Finset.range n, (m * (6 * k + 1) + k) := rfl

/-- Number of elementary rational operations in `lllRatReduceStep` at index `idx`. -/
def lllRatReduceStepArithOps (idx k : ℕ) : ℕ := idx * (6 * k + 1)

theorem lllRatReduceStepArithOps_def (idx k : ℕ) :
    lllRatReduceStepArithOps idx k = idx * (6 * k + 1) := rfl

/-- Number of elementary rational operations in `lllRatOrderingBool`. -/
def lllRatOrderingArithOps (n k : ℕ) : ℕ := lllRatGsoArithOps n k + 6 * k + 5

theorem lllRatOrderingArithOps_def (n k : ℕ) :
    lllRatOrderingArithOps n k = lllRatGsoArithOps n k + 6 * k + 5 := rfl

/-- Total elementary rational operations executed in one iteration of `lllRatStep`. -/
def lllRatStepArithOps (n k idx : ℕ) : ℕ :=
  if 1 ≤ idx ∧ idx < n then lllRatReduceStepArithOps idx k + lllRatOrderingArithOps n k else 0

theorem lllRatStepArithOps_def (n k idx : ℕ) : lllRatStepArithOps n k idx =
    if 1 ≤ idx ∧ idx < n then lllRatReduceStepArithOps idx k + lllRatOrderingArithOps n k
    else 0 := rfl

/-- Whenever `n ≤ k` and `1 ≤ k`, the rational arithmetic operation count `lllRatStepArithOps`
of one LLL iteration at any index `idx` is at most `25 * k ^ 3`. -/
theorem lllRatStepArithOps_le_cube {n k idx : ℕ} (hnk : n ≤ k) (hk : 1 ≤ k) :
    lllRatStepArithOps n k idx ≤ 25 * k ^ 3 := by
  rw [lllRatStepArithOps_def]; split_ifs with h
  · rw [lllRatOrderingArithOps_def, lllRatReduceStepArithOps_def, lllRatGsoArithOps_def]
    obtain ⟨_, _, _, _, _, _, _⟩ := cube_poly_bounds hnk hk (c := 0)
    have hidx : idx * (6 * k + 1) ≤ 6 * (n * k) + n :=
      (Nat.mul_le_mul_right _ h.2.le).trans_eq (by ring)
    have hgso : ∑ m ∈ Finset.range n, (m * (6 * k + 1) + k) ≤ 6 * (n * n * k) + n * n + n * k :=
      (Finset.sum_le_sum fun m hm ↦ Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Finset.mem_range.mp hm).le) k).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]; ring)
    linarith
  · exact Nat.zero_le _

/-- Schoolbook quadratic bit-operation cost `(ratBitSize x + ratBitSize y + 1)²`. -/
def ratOpBitCost (x y : ℚ) : ℕ := (ratBitSize x + ratBitSize y + 1) ^ 2

theorem ratOpBitCost_def (x y : ℚ) : ratOpBitCost x y = (ratBitSize x + ratBitSize y + 1) ^ 2 := rfl

/-- Schoolbook bit-operation cost of `ratDot u v` on the actual rational operands. -/
def ratVecPairBitCost {k : ℕ} (u v : Fin k → ℚ) : ℕ :=
  ∑ r : Fin k, (ratOpBitCost (u r) (v r) + ratOpBitCost (ratDotPartial u v r.1 r.2.le) (u r * v r))

/-- Schoolbook bit-operation cost of computing `lllRatGso Q`. -/
def lllRatGsoBitCost {n k : ℕ} (Q : Fin n → Fin k → ℚ) : ℕ :=
  let G := lllRatGso Q
  ∑ i : Fin n, ((∑ s : Fin i.1, let j : Fin n := ⟨s.1, s.2.trans i.2⟩
      (ratVecPairBitCost (Q i) (G j) + ratVecPairBitCost (G j) (G j) +
        ratOpBitCost (ratDot (Q i) (G j)) (ratDot (G j) (G j)) +
        ∑ r : Fin k, (ratOpBitCost (lllRatMu Q i j) (G j r) +
          ratOpBitCost (Q i r - lllRatGsoPartial Q i s.1 s.2.le r) (lllRatMu Q i j * G j r)))) +
      ∑ r : Fin k, ratOpBitCost (Q i r) (Q i r - lllRatGsoPartial Q i i.1 le_rfl r))

/-- Schoolbook bit-operation cost of one pairwise size-reduction update `lllRatReducePair Q i j`. -/
def lllRatReducePairBitCost {n k : ℕ} (Q : Fin n → Fin k → ℚ) (i j : Fin n) : ℕ :=
  let G := lllRatGso Q; let μ := lllRatMu Q i j; let q : ℚ := nearestIntRat μ
  ratVecPairBitCost (Q i) (G j) + ratVecPairBitCost (G j) (G j) +
    ratOpBitCost (ratDot (Q i) (G j)) (ratDot (G j) (G j)) +
    ∑ r : Fin k, (ratOpBitCost q (Q j r) + ratOpBitCost (Q i r) (q * Q j r))

/-- Schoolbook bit-operation cost of the descending reduction loop `lllRatReduceFrom Q i m hm`. -/
def lllRatReduceFromBitCost {n k : ℕ} (Q : Fin n → Fin k → ℚ) (i : Fin n) :
    (m : ℕ) → m ≤ i.1 → ℕ
  | 0, _ => 0
  | m + 1, hm =>
    let j : Fin n := ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩
    lllRatReducePairBitCost Q i j +
      lllRatReduceFromBitCost (lllRatReducePair Q i j) i m (Nat.le_of_succ_le hm)

/-- Schoolbook bit-operation cost of evaluating `lllRatOrderingBool δ Q i hi`. -/
def lllRatOrderingBitCost {n k : ℕ} (δ : ℚ) (Q : Fin n → Fin k → ℚ) (i : Fin n)
    (hi : 1 ≤ i.1) : ℕ :=
  let iprev : Fin n :=
    ⟨i.1 - 1, (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi) Nat.zero_lt_one).trans i.2⟩
  let G := lllRatGso Q; let dprev := ratDot (G iprev) (G iprev); let di := ratDot (G i) (G i)
  let μ := ratDot (Q i) (G iprev) / dprev
  lllRatGsoBitCost Q + ratVecPairBitCost (Q i) (G iprev) + ratVecPairBitCost (G iprev) (G iprev) +
    ratVecPairBitCost (G i) (G i) + ratOpBitCost (ratDot (Q i) (G iprev)) dprev +
    ratOpBitCost μ μ + ratOpBitCost δ (μ ^ 2) + ratOpBitCost (δ - μ ^ 2) dprev +
    ratOpBitCost ((δ - μ ^ 2) * dprev) di

/-- Schoolbook bit-operation cost of one iteration of `lllRatStep δ s`. -/
def lllRatStepBitCost {n k : ℕ} (δ : ℚ) (s : LLLState n (Fin k → ℚ)) : ℕ :=
  if h : 1 ≤ s.idx ∧ s.idx < n then
    let i : Fin n := ⟨s.idx, h.2⟩
    lllRatReduceFromBitCost s.basis i i.1 le_rfl +
      lllRatOrderingBitCost δ (lllRatReduceStep s.basis i) i h.1
  else 0

theorem lllRatStepBitCost_def {n k : ℕ} (δ : ℚ) (s : LLLState n (Fin k → ℚ)) :
    lllRatStepBitCost δ s =
      if h : 1 ≤ s.idx ∧ s.idx < n then
        let i : Fin n := ⟨s.idx, h.2⟩
        lllRatReduceFromBitCost s.basis i i.1 le_rfl +
          lllRatOrderingBitCost δ (lllRatReduceStep s.basis i) i h.1
      else 0 := rfl

private lemma ratOpBitCost_le_of (M' : ℕ) {x y : ℚ} {A B : ℕ} (hx : ratBitSize x ≤ A)
    (hy : ratBitSize y ≤ B) (hM' : A + B + 1 ≤ M') : ratOpBitCost x y ≤ M' ^ 2 := by
  rw [ratOpBitCost_def]; exact Nat.pow_le_pow_left (by omega) 2

private lemma sum_fin_le_mul {k a : ℕ} {f : Fin k → ℕ} (hf : ∀ r, f r ≤ a) :
    ∑ r : Fin k, f r ≤ k * a :=
  (Finset.sum_le_sum fun r _ ↦ hf r).trans_eq (by rw [Finset.sum_const, Finset.card_fin,
    Nat.nsmul_eq_mul])

private lemma ratVecPairBitCost_le {k M : ℕ} {u v : Fin k → ℚ}
    (hu : ∀ r, ratBitSize (u r) ≤ M) (hv : ∀ r, ratBitSize (v r) ≤ M)
    (hdot : ∀ r : Fin k, ratBitSize (ratDotPartial u v r.1 r.2.le) ≤ M) :
    ratVecPairBitCost u v ≤ 2 * k * (3 * M + 1) ^ 2 :=
  (sum_fin_le_mul fun r ↦ Nat.add_le_add (ratOpBitCost_le_of (3 * M + 1) (hu r) (hv r) (by omega))
    (ratOpBitCost_le_of (3 * M + 1) (hdot r) ((ratBitSize_mul_le _ _).trans
      (Nat.add_le_add (hu r) (hv r))) (by omega))).trans_eq (by ring)

private lemma state_bitCosts_le_of_bounds {n k M : ℕ} {δ : ℚ} {Q : Fin n → Fin k → ℚ}
    (hb : StateBitBounds Q M M M M M) :
    lllRatGsoBitCost Q ≤ lllRatGsoArithOps n k * (6 * M + 2) ^ 2 ∧
      (∀ i j, lllRatReducePairBitCost Q i j ≤ (6 * k + 1) * (3 * M + 1) ^ 2) ∧
      (∀ i hi, lllRatOrderingBitCost δ Q i hi ≤
        lllRatOrderingArithOps n k * (2 * ratBitSize δ + 6 * M + 2) ^ 2) := by
  let C₁ := (6 * M + 2) ^ 2; let C₂ := (3 * M + 1) ^ 2; let C₃ := (2 * ratBitSize δ + 6 * M + 2) ^ 2
  have hC₁_C₃ : C₁ ≤ C₃ := Nat.pow_le_pow_left (by omega) 2
  have hC₂_C₁ : C₂ ≤ C₁ := Nat.pow_le_pow_left (by omega) 2
  have hdot_QG : ∀ i j, ratBitSize (ratDot (Q i) (lllRatGso Q j)) ≤ M := fun i j ↦ by
    rw [← ratDotPartial_self]; exact hb.2.2.2.2.1 i j k le_rfl
  have hdot_GG : ∀ j, ratBitSize (ratDot (lllRatGso Q j) (lllRatGso Q j)) ≤ M := fun j ↦ by
    rw [← ratDotPartial_self]; exact hb.2.2.2.2.2 j k le_rfl
  have hvp_QG := fun i j ↦
    ratVecPairBitCost_le (hb.1 i) (hb.2.1 j) fun r ↦ hb.2.2.2.2.1 i j r.1 r.2.le
  have hvp_GG := fun j ↦
    ratVecPairBitCost_le (hb.2.1 j) (hb.2.1 j) fun r ↦ hb.2.2.2.2.2 j r.1 r.2.le
  have hC₁ : ∀ {a b}, ratBitSize a ≤ 4 * M + 1 → ratBitSize b ≤ 2 * M → ratOpBitCost a b ≤ C₁ :=
    fun ha hb' ↦ ratOpBitCost_le_of (6 * M + 2) ha hb' (by omega)
  have hsub_le : ∀ (i : Fin n) (p : ℕ) (hp : p ≤ i.1) (r : Fin k),
      ratBitSize (Q i r - lllRatGsoPartial Q i p hp r) ≤ 4 * M + 1 := fun i p hp r ↦
    (ratBitSize_sub_le (Q i r) _).trans (by have := hb.1 i r; have := hb.2.2.1 i p hp r; omega)
  have hgso : lllRatGsoBitCost Q ≤ lllRatGsoArithOps n k * C₁ := by
    have hinner : ∀ (i : Fin n) (s : Fin i.1), let j : Fin n := ⟨s.1, s.2.trans i.2⟩
        ratVecPairBitCost (Q i) (lllRatGso Q j) +
          ratVecPairBitCost (lllRatGso Q j) (lllRatGso Q j) +
          ratOpBitCost (ratDot (Q i) (lllRatGso Q j)) (ratDot (lllRatGso Q j) (lllRatGso Q j)) +
          ∑ r : Fin k, (ratOpBitCost (lllRatMu Q i j) (lllRatGso Q j r) +
            ratOpBitCost (Q i r - lllRatGsoPartial Q i s.1 s.2.le r)
              (lllRatMu Q i j * lllRatGso Q j r)) ≤ (6 * k + 1) * C₁ := fun i s ↦ by
      let j : Fin n := ⟨s.1, s.2.trans i.2⟩
      have hd := hC₁ ((hdot_QG i j).trans (by omega)) ((hdot_GG j).trans (by omega))
      have hr : ∑ r : Fin k, (ratOpBitCost (lllRatMu Q i j) (lllRatGso Q j r) +
          ratOpBitCost (Q i r - lllRatGsoPartial Q i s.1 s.2.le r)
            (lllRatMu Q i j * lllRatGso Q j r)) ≤ 2 * k * C₁ :=
        (sum_fin_le_mul fun r ↦ Nat.add_le_add
          (hC₁ ((hb.2.2.2.1 i j).trans (by omega)) ((hb.2.1 j r).trans (by omega)))
          (hC₁ (hsub_le i s.1 s.2.le r) ((ratBitSize_mul_le _ _).trans
            (by have := hb.2.2.2.1 i j; have := hb.2.1 j r; omega)))).trans_eq (by ring)
      have h1 := (hvp_QG i j).trans (Nat.mul_le_mul_left (2 * k) hC₂_C₁)
      have h2 := (hvp_GG j).trans (Nat.mul_le_mul_left (2 * k) hC₂_C₁)
      change _ ≤ _; linarith
    have htail : ∀ i : Fin n, ∑ r : Fin k,
        ratOpBitCost (Q i r) (Q i r - lllRatGsoPartial Q i i.1 le_rfl r) ≤ k * C₁ := fun i ↦
      sum_fin_le_mul fun r ↦
        ratOpBitCost_le_of (6 * M + 2) (hb.1 i r) (hsub_le i i.1 le_rfl r) (by omega)
    calc lllRatGsoBitCost Q ≤ ∑ i : Fin n, (i.1 * ((6 * k + 1) * C₁) + k * C₁) :=
          Finset.sum_le_sum fun i _ ↦ Nat.add_le_add ((Finset.sum_le_sum fun s _ ↦
            hinner i s).trans_eq (by rw [Finset.sum_const, Finset.card_fin, Nat.nsmul_eq_mul]))
            (htail i)
      _ = lllRatGsoArithOps n k * C₁ := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ m * ((6 * k + 1) * C₁) + k * C₁),
            lllRatGsoArithOps_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hred : ∀ i j, lllRatReducePairBitCost Q i j ≤ (6 * k + 1) * C₂ := fun i j ↦ by
    have hd : ratOpBitCost (ratDot (Q i) (lllRatGso Q j))
        (ratDot (lllRatGso Q j) (lllRatGso Q j)) ≤ C₂ :=
      ratOpBitCost_le_of (3 * M + 1) (hdot_QG i j) (hdot_GG j) (by omega)
    have hr : ∑ r : Fin k, (ratOpBitCost (nearestIntRat (lllRatMu Q i j) : ℚ) (Q j r) +
        ratOpBitCost (Q i r) ((nearestIntRat (lllRatMu Q i j) : ℚ) * Q j r)) ≤ 2 * k * C₂ :=
      (sum_fin_le_mul fun r ↦ by
        have hq := (ratBitSize_nearestIntRat_le (lllRatMu Q i j)).trans (hb.2.2.2.1 i j)
        exact Nat.add_le_add (ratOpBitCost_le_of (3 * M + 1) hq (hb.1 j r) (by omega))
          (ratOpBitCost_le_of (3 * M + 1) (hb.1 i r)
            ((ratBitSize_mul_le _ _).trans (Nat.add_le_add hq (hb.1 j r)))
            (by omega))).trans_eq (by ring)
    have h1 := hvp_QG i j; have h2 := hvp_GG j
    change _ + _ + _ + _ ≤ (6 * k + 1) * C₂
    have h1' : ratVecPairBitCost (Q i) (lllRatGso Q j) ≤ 2 * k * C₂ := h1
    have h2' : ratVecPairBitCost (lllRatGso Q j) (lllRatGso Q j) ≤ 2 * k * C₂ := h2
    linarith
  have hord : ∀ i hi, lllRatOrderingBitCost δ Q i hi ≤ lllRatOrderingArithOps n k * C₃ :=
    fun i hi ↦ by
      let iprev : Fin n :=
        ⟨i.1 - 1, (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi) Nat.zero_lt_one).trans i.2⟩
      let dprev := ratDot (lllRatGso Q iprev) (lllRatGso Q iprev)
      let μ := ratDot (Q i) (lllRatGso Q iprev) / dprev
      have hμ_eq : μ = lllRatMu Q i iprev := rfl
      have hμsq : ratBitSize (μ ^ 2) ≤ 2 * M := by
        rw [hμ_eq, sq]; exact (ratBitSize_mul_le _ _).trans (by have := hb.2.2.2.1 i iprev; omega)
      have hsub : ratBitSize (δ - μ ^ 2) ≤ 2 * ratBitSize δ + 4 * M + 1 :=
        (ratBitSize_sub_le δ (μ ^ 2)).trans (by omega)
      have hC₃ : ∀ {a b}, ratBitSize a ≤ 2 * ratBitSize δ + 5 * M + 1 → ratBitSize b ≤ M →
          ratOpBitCost a b ≤ C₃ := fun ha hb' ↦
        ratOpBitCost_le_of (2 * ratBitSize δ + 6 * M + 2) ha hb' (by omega)
      have hd1 := (hC₁ ((hdot_QG i iprev).trans (by omega))
        ((hdot_GG iprev).trans (by omega))).trans hC₁_C₃
      have hd2 := (hC₁ (hμ_eq ▸ (hb.2.2.2.1 i iprev).trans (by omega))
        (hμ_eq ▸ (hb.2.2.2.1 i iprev).trans (by omega))).trans hC₁_C₃
      have hd3 : ratOpBitCost δ (μ ^ 2) ≤ C₃ := ratOpBitCost_le_of
        (2 * ratBitSize δ + 6 * M + 2) (le_rfl : ratBitSize δ ≤ ratBitSize δ) hμsq (by omega)
      have hd4 := hC₃ (hsub.trans (by omega)) (hdot_GG iprev)
      have hd5 := hC₃ ((ratBitSize_mul_le _ _).trans
        ((Nat.add_le_add hsub (hdot_GG iprev)).trans (by omega))) (hdot_GG i)
      have hgso' := hgso.trans (Nat.mul_le_mul_left _ hC₁_C₃)
      have hv1 := (hvp_QG i iprev).trans (Nat.mul_le_mul_left _ (hC₂_C₁.trans hC₁_C₃))
      have hv2 := (hvp_GG iprev).trans (Nat.mul_le_mul_left _ (hC₂_C₁.trans hC₁_C₃))
      have hv3 := (hvp_GG i).trans (Nat.mul_le_mul_left _ (hC₂_C₁.trans hC₁_C₃))
      rw [lllRatOrderingBitCost, lllRatOrderingArithOps_def]; change _ ≤ _; linarith
  exact ⟨hgso, hred, hord⟩

private lemma state_bitCosts_le_M0 {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ Q : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (hliQ : LinearIndependent ℝ (ratBasisToReal Q))
    (t : ℕ) (hInt : IsIntBasis ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q))
    (hgso : gsoVec (ratBasisToReal Q) = gsoVec (ratBasisToReal (lllRatTrace δ Q₀ t).basis))
    (hnorm : ∀ j : Fin n, ‖((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q) j‖ <
      (2 : ℝ) ^ (k + 3 * n + 2 * (c * n * k + c + k) + n * (2 * (c * n * k + c) + k) + 1)) :
    let M₀ := (34 * c + 20) * k ^ 3
    lllRatGsoBitCost Q ≤ lllRatGsoArithOps n k * (6 * M₀ + 2) ^ 2 ∧
      (∀ i j, lllRatReducePairBitCost Q i j ≤ (6 * k + 1) * (3 * M₀ + 1) ^ 2) ∧
      (∀ i hi, lllRatOrderingBitCost δ Q i hi ≤
        lllRatOrderingArithOps n k * (2 * ratBitSize δ + 6 * M₀ + 2) ^ 2) := by
  intro M₀; have hb := ratBitSize_state_bounds hδ hk hQ₀ hli hliQ t hInt hgso hnorm
  have hM0 := cube_M0_le (rank_le_dim_of_linearIndependent hli) hk (c := c)
  exact state_bitCosts_le_of_bounds
    (stateBitBounds_mono hb (by omega) (by omega) (by omega) (by omega) hM0)

private lemma lllRatReduceFromBitCost_le_aux {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (i : Fin n) :
    let Q_t := (lllRatTrace δ Q₀ t).basis
    let N := ratBasisDenomLCM Q₀; let M₀ := (34 * c + 20) * k ^ 3
    ∀ (m steps : ℕ) (hm : m ≤ i.1), steps + m ≤ i.1 → ∀ (Q : Fin n → Fin k → ℚ),
      let B := (N : ℝ) • ratBasisToReal Q
      IsIntBasis B → LinearIndependent ℝ B →
      gsoVec (ratBasisToReal Q) = gsoVec (ratBasisToReal Q_t) →
      IsPrefixLLLReduced (δ : ℝ) B i.1 →
      (∀ j : Fin n, j ≠ i → ‖B j‖ < (2 : ℝ) ^ (c * n * k + c + k)) →
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun q ↦ |gsoMu B i q|) + 1 ≤
        (8 : ℝ) ^ steps * (2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k) + 1) →
      lllRatReduceFromBitCost Q i m hm ≤ m * (6 * k + 1) * (3 * M₀ + 1) ^ 2 := by
  intro Q_t N M₀ m; induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; exact Nat.zero_le _
  | succ m ih =>
    intro steps hm hsum Q B hB_int hB_li hgso hpref hother hmu_sup
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q₀).ne'
    have hQ_li : LinearIndependent ℝ (ratBasisToReal Q) :=
      (linearIndependent_smul_iff hN_ne _).mp hB_li
    have hnorm :=
      norm_lt_of_gsoMu_bound hδ (Fin.pos i) hk hQ₀ hli t i (by omega) hgso hother hmu_sup
    let j : Fin n := ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩
    have hpair := (state_bitCosts_le_M0 hδ hk hQ₀ hli hQ_li t hB_int hgso hnorm).2.1 i j
    have hji : j ≠ i := Fin.ne_of_val_ne (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).ne
    have hlt_ji : j < i := Fin.lt_def.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
    let Q' := lllRatReducePair Q i j
    have hB'_eq : (N : ℝ) • ratBasisToReal Q' = lllReducePair B i j := by
      rw [ratBasisToReal_lllRatReducePair, lllReducePair_smul hN_ne]
    have hsup_next : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
        (fun q ↦ |gsoMu ((N : ℝ) • ratBasisToReal Q') i q|) + 1 ≤
        (8 : ℝ) ^ (steps + 1) *
          (2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k) + 1) := by
      rw [hB'_eq, pow_succ', mul_assoc]
      exact (sup_abs_gsoMu_lllReducePair_le hlt_ji hpref).trans
        (mul_le_mul_of_nonneg_left hmu_sup (by norm_num : (0 : ℝ) ≤ 8))
    have hrest := ih (steps + 1) (Nat.le_of_succ_le hm) (by omega) Q'
      (hB'_eq ▸ isIntBasis_lllReducePair hB_int i j)
      (hB'_eq ▸ linearIndependent_lllReducePair hB_li hji)
      (by rw [ratBasisToReal_lllRatReducePair, gsoVec_lllReducePair hlt_ji, hgso])
      (hB'_eq ▸ isPrefixLLLReduced_lllReducePair hlt_ji hpref)
      (fun q hqi ↦ by rw [hB'_eq, lllReducePair_apply_ne B i j hqi]; exact hother q hqi) hsup_next
    change lllRatReducePairBitCost Q i j + lllRatReduceFromBitCost Q' i m (Nat.le_of_succ_le hm) ≤ _
    calc lllRatReducePairBitCost Q i j + lllRatReduceFromBitCost Q' i m (Nat.le_of_succ_le hm)
        ≤ (6 * k + 1) * (3 * M₀ + 1) ^ 2 + m * (6 * k + 1) * (3 * M₀ + 1) ^ 2 :=
          Nat.add_le_add hpair hrest
      _ = (m + 1) * (6 * k + 1) * (3 * M₀ + 1) ^ 2 := by ring

/-- For rational `(δ : ℝ) ≤ 1`, `1 ≤ k`, and a `c`-bit rational table `Q₀ : Fin n → Fin k → ℚ`
with `ℝ`-linearly independent `ratBasisToReal Q₀`, the schoolbook bit-operation cost
`lllRatStepBitCost δ (lllRatTrace δ Q₀ t)` at every step `t` is at most
`25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 9`. -/
theorem lllRatStepBitCost_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) :
    lllRatStepBitCost δ (lllRatTrace δ Q₀ t) ≤
      25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 9 := by
  set st := lllRatTrace δ Q₀ t
  by_cases h : 1 ≤ st.idx ∧ st.idx < n
  · obtain ⟨h1, hlt⟩ := h; have hn : 0 < n := Nat.zero_lt_of_lt hlt
    have hnk := rank_le_dim_of_linearIndependent hli
    let i : Fin n := ⟨st.idx, hlt⟩; let N := ratBasisDenomLCM Q₀
    obtain ⟨_, _, hB_t_int, hB_t_li, hnorm_t, hpref⟩ := lllTrace_scaled_setup hδ hn hk hQ₀ hli t
    have hsup_init : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
        (fun q ↦ |gsoMu ((N : ℝ) • ratBasisToReal st.basis) i q|) + 1 ≤
        (8 : ℝ) ^ 0 * (2 : ℝ) ^ (c * n * k + c + k + n * (2 * (c * n * k + c) + k) + 1) := by
      rw [pow_zero, one_mul]; exact lllTrace_mu_sup_init_le hδ hn hk hQ₀ hli t i
    have hred_cost := lllRatReduceFromBitCost_le_aux hδ hk hQ₀ hli t i i.1 0 le_rfl (by omega)
      st.basis hB_t_int hB_t_li rfl hpref (fun j _ ↦ hnorm_t j) hsup_init
    have hb := ratBitSize_reduceFrom_bounds hδ hk hQ₀ hli t hlt i.1 le_rfl
    have hM0 := cube_M0_le hnk hk (c := c); let M₀ := (34 * c + 20) * k ^ 3
    have hord_cost := (state_bitCosts_le_of_bounds (δ := δ)
      (stateBitBounds_mono hb (by omega) (by omega) (by omega) (by omega) hM0)).2.2 i h1
    let C := (2 * ratBitSize δ + 6 * M₀ + 2) ^ 2
    have hred_C : lllRatReduceFromBitCost st.basis i i.1 le_rfl ≤
        lllRatReduceStepArithOps st.idx k * C :=
      hred_cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    have hstep_ops : lllRatStepArithOps n k st.idx ≤ 25 * k ^ 3 := lllRatStepArithOps_le_cube hnk hk
    simp only [lllRatStepArithOps_def, h1, hlt, and_self, ↓reduceIte] at hstep_ops
    have hC_le : C ≤ (2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 6 := by
      have h1k := Nat.one_le_pow 3 k hk
      have hlin : 2 * ratBitSize δ + 6 * M₀ + 2 ≤ (2 * ratBitSize δ + 204 * c + 122) * k ^ 3 := by
        dsimp only [M₀]; have hδk : 2 * ratBitSize δ ≤ (2 * ratBitSize δ) * k ^ 3 :=
          Nat.le_mul_of_pos_right _ h1k
        linarith
      exact (Nat.pow_le_pow_left hlin 2).trans_eq (by ring)
    have heq_cost : lllRatStepBitCost δ st = lllRatReduceFromBitCost st.basis i i.1 le_rfl +
        lllRatOrderingBitCost δ (lllRatReduceStep st.basis i) i h1 := by
      rw [lllRatStepBitCost_def, dite_eq_left_of_eq_true (eq_true ⟨h1, hlt⟩)]
    calc lllRatStepBitCost δ st
        = lllRatReduceFromBitCost st.basis i i.1 le_rfl +
            lllRatOrderingBitCost δ (lllRatReduceStep st.basis i) i h1 := heq_cost
      _ ≤ (lllRatReduceStepArithOps st.idx k + lllRatOrderingArithOps n k) * C := by
          rw [Nat.add_mul]; exact Nat.add_le_add hred_C hord_cost
      _ ≤ (25 * k ^ 3) * ((2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 6) :=
          Nat.mul_le_mul hstep_ops hC_le
      _ = 25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 9 := by ring
  · have h0 : lllRatStepBitCost δ st = 0 := by
      rw [lllRatStepBitCost_def, dite_eq_right_of_eq_false (eq_false h)]
    rw [h0]; exact Nat.zero_le _

/-- For rational `(δ : ℝ) ≤ 1` and bit bound `c`, there exists `C > 0` such that on every `c`-bit
rational table `Q₀ : Fin n → Fin k → ℚ` in ambient dimension `1 ≤ k` with `ℝ`-linearly
independent `ratBasisToReal Q₀`, `lllRatStepBitCost δ (lllRatTrace δ Q₀ t) ≤ C * k ^ 9` for all
`t`. -/
theorem lllRatStepBitCost_le_poly {c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {Q₀ : Fin n → Fin k → ℚ},
      IsBitBoundedRat c Q₀ → LinearIndependent ℝ (ratBasisToReal Q₀) → ∀ t : ℕ,
        lllRatStepBitCost δ (lllRatTrace δ Q₀ t) ≤ C * k ^ 9 :=
  ⟨25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2, by positivity,
    fun {_ _} hk {_} hQ₀ hli t ↦ lllRatStepBitCost_le hδ hk hQ₀ hli t⟩

end ComplexityBounds

end Papers.arxiv_2410_22196
