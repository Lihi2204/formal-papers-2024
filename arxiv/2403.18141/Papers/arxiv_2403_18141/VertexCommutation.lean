module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18141.VertexOperators
public import Papers.arxiv_2403_18141.WickDeterminant

/-!
# Vertex Operator Commutation, Skew-Cauchy Identity, and Analytic $\Gamma_-$

Formalizes homogeneous and analytic commutation of $\Gamma_\pm(t)$, skew-Schur coordinates of
$\Gamma_-^{(d)}$, the analytic skew-Cauchy identity, $\Gamma_-(t')$ on `WedgeHilbert` with
exponential energy decay and semigroup law, Hilbert-space vertex commutation, and $\tilde{\tau}_n$
(`arXiv:2403.18141v3`, Sections 4.2--4.3).

## Source correspondence
* Section 4.2 (`2D_Toda_mult._schur._main_1_.tex` lines 500--504):
  `gammaPlusHomog_mul_gammaMinusHomog`, `gammaPlusCoord_gammaMinusFock`,
  `fockPairing_gammaMinusVac_gammaPlus` (`eq:commutevertex`).
* Section 4.3 (`2D_Toda_mult._schur._main_1_.tex` line 534): `tildeTauFn`.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex DirectSum Filter Finset LaurentSeries Topology
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 0. Internal pairing and Fock-basis helpers -/

private abbrev pn (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
private lemma fp_add_l (u₁ u₂ v : WedgeHilbert) : fockPairing (u₁ + u₂) v =
    fockPairing u₁ v + fockPairing u₂ v := by
  have h (w : WedgeHilbert) : Summable fun S ↦ w S * v S :=
    .of_norm (summable_norm_mul_of_wedgeHilbert w v)
  rw [fockPairing_def, fockPairing_def, fockPairing_def, ← (h u₁).tsum_add (h u₂)]
  exact tsum_congr fun _ ↦ add_mul _ _ _
private lemma fp_smul_l (a : ℂ) (u v : WedgeHilbert) : fockPairing (a • u) v =
    a * fockPairing u v := by
  rw [fockPairing_def, fockPairing_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp [mul_assoc]
private lemma fp_add_r (u v₁ v₂ : WedgeHilbert) : fockPairing u (v₁ + v₂) =
    fockPairing u v₁ + fockPairing u v₂ := by
  rw [fockPairing_comm, fp_add_l, fockPairing_comm v₁, fockPairing_comm v₂]
private lemma fp_smul_r (a : ℂ) (u v : WedgeHilbert) : fockPairing u (a • v) =
    a * fockPairing u v := by rw [fockPairing_comm, fp_smul_l, fockPairing_comm v]
private lemma fp_sum_l {ι : Type*} (s : Finset ι) (f : ι → WedgeHilbert) (v : WedgeHilbert) :
    fockPairing (∑ i ∈ s, f i) v = ∑ i ∈ s, fockPairing (f i) v := by
  simp_rw [fockPairing_def, lp.coeFn_sum, Finset.sum_apply, sum_mul]
  exact Summable.tsum_finsetSum fun i _ ↦ .of_norm (summable_norm_mul_of_wedgeHilbert (f i) v)
private lemma fp_sum_r {ι : Type*} (s : Finset ι) (u : WedgeHilbert) (f : ι → WedgeHilbert) :
    fockPairing u (∑ i ∈ s, f i) = ∑ i ∈ s, fockPairing u (f i) := by
  rw [fockPairing_comm, fp_sum_l]; exact sum_congr rfl fun _ _ ↦ fockPairing_comm _ _
private lemma fp_fb_l (S : MayaState) (x : FermionFock ℂ) : fockPairing (fockToHilbert
    (fermBasis ℂ S)) (fockToHilbert x) = x S := by
  rw [fockToHilbert_fermBasis, fockPairing_wedgeBasis_left, fockToHilbert_apply_eval]
private lemma eqMaya (S : MayaState) : ∃ c μ, S = mayaOfShiftedYoung c μ :=
  ⟨_, _, by rw [← mayaStateEquivIntProdYoung_symm_apply, Equiv.symm_apply_apply]⟩
private lemma eSymm (p : ℤ × YoungDiagram) : mayaStateEquivIntProdYoung.symm p =
    mayaOfShiftedYoung p.1 p.2 := mayaStateEquivIntProdYoung_symm_apply p
private lemma eMaya (c : ℤ) (μ : YoungDiagram) : mayaStateEquivIntProdYoung
    (mayaOfShiftedYoung c μ) = (c, μ) := by rw [← eSymm (c, μ), Equiv.apply_symm_apply]
private lemma meM (c : ℤ) (μ : YoungDiagram) : mayaEnergy (mayaOfShiftedYoung c μ) =
    μ.card + (c : ℝ) ^ 2 / 2 := mayaEnergy_mayaOfShiftedYoung c μ
private lemma card_le_sub {κ μ : YoungDiagram} (h : κ ∈ μ.subdiagrams) : κ.card ≤ μ.card :=
  card_le_card (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp h))
private lemma skewNMem {μ lam : YoungDiagram} (h : μ ∉ lam.subdiagrams) (t : ParamSeq) :
    skewSchurSpec μ lam t = 0 :=
  skewSchurSpec_eq_zero_of_not_le (fun hle ↦ h (YoungDiagram.mem_subdiagrams.mpr hle)) t
private lemma skewSchurSpec_mul_star (κ μ : YoungDiagram) (t : ParamSeq) : skewSchurSpec κ μ t *
    skewSchurSpec κ μ (fun k ↦ star (t k)) = ((‖skewSchurSpec κ μ t‖ ^ 2 : ℝ) : ℂ) := by
  rw [skewSchurSpec_star]; simp [RCLike.star_def, RCLike.mul_conj]
private lemma summ_fst (c : ℤ) (g : YoungDiagram → ℝ) : Summable (fun p : ℤ × YoungDiagram ↦
    if c = p.1 then g p.2 else 0) ↔ Summable g := by
  rw [← (Prod.mk_right_injective c).summable_iff (f := fun p : ℤ × YoungDiagram ↦
    if c = p.1 then g p.2 else 0) fun p hp ↦ ite_eq_right fun h ↦ hp ⟨p.2, Prod.ext h rfl⟩]
  simp [Function.comp_def]
private lemma tsum_fst {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (c : ℤ)
    (g : YoungDiagram → α) : (∑' p : ℤ × YoungDiagram, if c = p.1 then g p.2 else 0) =
      ∑' lam : YoungDiagram, g lam := by
  rw [← (Prod.mk_right_injective c).tsum_eq (f := fun p : ℤ × YoungDiagram ↦ if c = p.1 then
    g p.2 else 0) fun p hp ↦ ⟨p.2, Prod.ext (by simp_all) rfl⟩]
  exact tsum_congr fun _ ↦ ite_eq_left rfl
private lemma tsum_smul_eval {α : Type*} {c : α → ℂ} {v : α → WedgeHilbert}
    (hs : Summable fun a ↦ c a • v a) (S : MayaState) :
    (∑' a, c a • v a) S = ∑' a, c a * v a S := by
  simpa only [innerSL_apply_apply, inner_wedgeBasis_left, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] using (hs.hasSum.mapL (innerSL ℂ (wedgeBasis S))).tsum_eq.symm
private lemma eval_sum_fb (s : Finset YoungDiagram) (c c' : ℤ) (μ : YoungDiagram)
    (f : YoungDiagram → ℂ) : (∑ κ ∈ s, f κ • fermBasis ℂ (mayaOfShiftedYoung c κ))
      (mayaOfShiftedYoung c' μ) = if c = c' ∧ μ ∈ s then f μ else 0 := by
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, fermBasis_def, Finsupp.single_apply, mayaOfShiftedYoung_inj]; split_ifs with h
  · exact (sum_eq_single μ (fun _ _ h ↦ by simp [h]) (fun m ↦ absurd h.2 m)).trans (by simp [h.1])
  · exact sum_eq_zero fun _ hκ ↦ by rw [ite_eq_right fun ⟨hc, hk⟩ ↦ h ⟨hc, hk ▸ hκ⟩, mul_zero]

/-! ### 1. Homogeneous $\Gamma_\pm$ transpose and skew-Schur coordinates -/

private lemma alphaEnd_neg_comm_gammaMinusHomog (r : ℕ+) (t' : ParamSeq) (d : ℕ) :
    alphaEnd (-(r : ℤ)) * gammaMinusHomog t' d = gammaMinusHomog t' d * alphaEnd (-(r : ℤ)) := by
  induction d using Nat.strong_induction_on with | _ d ih => ?_
  rcases d with _ | d; · simp
  rw [gammaMinusHomog_succ, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun j hj ↦ ?_); have := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have ha := lie_alphaEnd (-(r : ℤ)) (-(j + 1 : ℤ))
  rw [ite_eq_right (by omega : -(r : ℤ) + -(j + 1 : ℤ) ≠ 0), Ring.lie_def, sub_eq_zero] at ha
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ha, mul_assoc, ih (d - j) (by omega), ← mul_assoc]
/-- Symmetric-pairing transpose identity between $\Gamma_+^{(d)}$ and $\Gamma_-^{(d)}$. -/
theorem fockPairing_gammaPlusHomog_left (t : ParamSeq) (d : ℕ) (x y : FermionFock ℂ) :
    fockPairing (fockToHilbert (gammaPlusHomog t d x)) (fockToHilbert y) =
      fockPairing (fockToHilbert x) (fockToHilbert (gammaMinusHomog t d y)) := by
  induction d using Nat.strong_induction_on generalizing x y with | _ d ih => ?_
  rcases d with _ | d; · simp
  simp only [gammaPlusHomog_succ, gammaMinusHomog_succ, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, fp_smul_l, fp_smul_r, fp_sum_l, fp_sum_r]
  refine congrArg _ (sum_congr rfl fun j hj ↦ ?_); have := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hc : alphaEnd (-(j + 1 : ℤ)) (gammaMinusHomog t (d - j) y) = gammaMinusHomog t (d - j)
      (alphaEnd (-(j + 1 : ℤ)) y) := congrArg (· y) (alphaEnd_neg_comm_gammaMinusHomog (pn j) t _)
  rw [mul_apply_eq_comp, fockPairing_alphaEnd (by omega : ((j : ℤ) + 1) ≠ 0),
    ih (d - j) (by omega), mul_apply_eq_comp, hc]
/-- Coordinate evaluation of $\Gamma_-^{(d)}(t') v_{\mathfrak{S}_c(\kappa)}$ at shifted
Young-diagram basis states. -/
theorem gammaMinusHomog_mayaOfShiftedYoung_coord (t' : ParamSeq) (d : ℕ) (c c' : ℤ)
    (κ μ : YoungDiagram) : gammaMinusHomog t' d (fermBasis ℂ (mayaOfShiftedYoung c κ))
      (mayaOfShiftedYoung c' μ) =
      if c = c' ∧ μ.card = κ.card + d then skewSchurSpec κ μ t' else 0 := by
  let M := mayaOfShiftedYoung
  rw [← fp_fb_l (M c' μ), ← fockPairing_gammaPlusHomog_left, fockPairing_comm, fp_fb_l]
  by_cases hcc : c = c'
  · subst hcc
    have heq k (hne : gammaPlusHomog t' k (fermBasis ℂ (M c μ)) (M c κ) ≠ 0) :
        μ.card = κ.card + k := by
      have hm := Finsupp.mem_support_iff.mpr hne; rw [fermBasis_def] at hm
      have := mayaEnergy_of_mem_support_gammaPlusHomog t' k hm; rw [meM, meM] at this
      exact_mod_cast (by linarith : (μ.card : ℝ) = κ.card + k)
    by_cases hcard : μ.card = κ.card + d
    · have hfl : d ≤ ⌊mayaEnergy (M c μ)⌋₊ := Nat.le_floor <| by
        have : (d : ℝ) ≤ μ.card := Nat.cast_le.mpr (by omega)
        rw [meM]; linarith [sq_nonneg (c : ℝ)]
      rw [ite_eq_left ⟨rfl, hcard⟩, show gammaPlusHomog t' d (fermBasis ℂ (M c μ)) (M c κ) =
          gammaPlusEnd t' (fermBasis ℂ (M c μ)) (M c κ) by
        rw [gammaPlusEnd_fermBasis, Finsupp.coe_finsetSum, Finset.sum_apply]
        exact (sum_eq_single d (fun k _ hk ↦ by_contra fun hn ↦ hk (by have := heq k hn; omega))
          (fun hn ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hfl)) hn)).symm,
        gammaPlusEnd_mayaOfShiftedYoung, eval_sum_fb]
      split_ifs with hm <;> [rfl; exact (skewNMem (fun h ↦ hm ⟨rfl, h⟩) t').symm]
    · rw [ite_eq_right fun h ↦ hcard h.2]; by_contra hne; exact hcard (heq d hne)
  · rw [ite_eq_right fun h ↦ hcc h.1, ← symmToFock_stableSchur, gammaPlusHomog_symmToFock,
      ← fp_fb_l (M c κ), fockPairing_comm, ← symmToFock_stableSchur, fockPairing_symmToFock,
      ite_eq_right (Ne.symm hcc)]
/-- Exact skew-Schur expansion of $\Gamma_-^{(d)}(t') v_{\mathfrak{S}_c(\kappa)}$. -/
theorem gammaMinusHomog_mayaOfShiftedYoung_apply (t' : ParamSeq) (d : ℕ) (c : ℤ)
    (κ : YoungDiagram) : gammaMinusHomog t' d (fermBasis ℂ (mayaOfShiftedYoung c κ)) =
      ∑ lam : (κ.card + d).Partition, skewSchurSpec κ (YoungDiagram.ofPartition lam) t' •
        fermBasis ℂ (mayaOfShiftedYoung c (YoungDiagram.ofPartition lam)) := by
  refine Finsupp.ext fun S ↦ ?_; obtain ⟨c', μ, rfl⟩ := eqMaya S
  rw [gammaMinusHomog_mayaOfShiftedYoung_coord, Finsupp.coe_finsetSum, Finset.sum_apply]
  split_ifs with h
  · exact ((sum_eq_single (μ.toPartition h.2) (fun lam _ hne ↦ by simp [fermBasis_def,
      show YoungDiagram.ofPartition lam ≠ μ from fun e ↦ hne (by subst e; simp)])
      (fun hn ↦ absurd (mem_univ _) hn)).trans (by simp [fermBasis_def, h.1])).symm
  · exact (sum_eq_zero fun lam _ ↦ by simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      fermBasis_def, Finsupp.single_apply, mayaOfShiftedYoung_inj]; rw [ite_eq_right
      fun ⟨hc, hl⟩ ↦ h ⟨hc, hl ▸ by simp⟩, mul_zero]).symm

/-! ### 2. Homogeneous vertex commutation relation -/

private lemma lie_mul_right (A B C : Module.End ℂ (FermionFock ℂ)) :
    ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel
private lemma lie_smul_right (a : ℂ) (A B : Module.End ℂ (FermionFock ℂ)) :
    ⁅A, a • B⁆ = a • ⁅A, B⁆ := by simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
private lemma lie_sum_right {ι : Type*} (s : Finset ι) (A : Module.End ℂ (FermionFock ℂ))
    (f : ι → Module.End ℂ (FermionFock ℂ)) : ⁅A, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅A, f i⁆ := by
  simp only [Ring.lie_def, mul_sum, sum_mul, sum_sub_distrib]
/-- Commutator $[\alpha_n, \Gamma_-^{(s)}(t')] = n t'_n \Gamma_-^{(s - n)}(t')$ for $n \ge 1$. -/
theorem lie_alphaEnd_gammaMinusHomog (n : ℕ+) (t' : ParamSeq) (s : ℕ) :
    ⁅alphaEnd (n : ℤ), gammaMinusHomog t' s⁆ =
      if (n : ℕ) ≤ s then ((n : ℂ) * t' n) • gammaMinusHomog t' (s - n) else 0 := by
  have hn1 : 1 ≤ (n : ℕ) := n.pos; let a : ℂ := (n : ℂ) * t' n; let G := gammaMinusHomog t'
  induction s using Nat.strong_induction_on with | _ s ih => ?_
  rcases s with _ | s; · simp [gammaMinusHomog_zero, Ring.lie_def]
  rw [gammaMinusHomog_succ, lie_smul_right, lie_sum_right]
  let f1 j := if (n : ℕ) = j + 1 then a • ((n : ℂ) • G (s - j)) else 0
  let f2 j := if (n : ℕ) ≤ s - j then
    a • (((j + 1 : ℂ) * t' (pn j)) • (alphaEnd (-(j + 1 : ℤ)) * G (s - j - n))) else 0
  have hterm j (hj : j ∈ range (s + 1)) : ⁅alphaEnd (n : ℤ), ((j + 1 : ℂ) * t' (pn j)) •
      (alphaEnd (-(j + 1 : ℤ)) * G (s - j))⁆ = f1 j + f2 j := by
    have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [lie_smul_right, lie_mul_right, lie_alphaEnd, ih (s - j) (by omega), smul_add]; congr 1
    · by_cases hnj : (n : ℕ) = j + 1
      · rw [ite_eq_left (by omega : (n : ℤ) + -(j + 1 : ℤ) = 0)]
        simp only [f1, hnj, ↓reduceIte, smul_mul_assoc, one_mul, Int.cast_natCast, smul_smul]
        rw [show pn j = n from Subtype.ext hnj.symm]; congr 1; dsimp [a]; push_cast [hnj]; ring
      · rw [ite_eq_right (by omega : (n : ℤ) + -(j + 1 : ℤ) ≠ 0)]; simp [f1, hnj]
    · by_cases hnsj : (n : ℕ) ≤ s - j
      · simp only [f2, hnsj, ↓reduceIte, mul_smul_comm, smul_smul]; congr 1; ring
      · simp [f2, hnsj]
  rw [sum_congr rfl hterm, sum_add_distrib]
  by_cases hns : (n : ℕ) ≤ s + 1
  · rw [ite_eq_left hns]
    have h1 : (∑ j ∈ range (s + 1), f1 j) = a • ((n : ℂ) • G (s + 1 - n)) := by
      dsimp only [f1]; rw [sum_eq_single ((n : ℕ) - 1) (fun _ _ _ ↦ ite_eq_right (by omega))
        (fun hn ↦ absurd (mem_range.mpr (by omega)) hn), ite_eq_left
        (Nat.sub_add_cancel hn1).symm, show s - ((n : ℕ) - 1) = s + 1 - n by omega]
    have h2 : (∑ j ∈ range (s + 1), f2 j) = a • (((s + 1 - n : ℕ) : ℂ) • G (s + 1 - n)) := by
      dsimp only [f2]; rcases eq_or_lt_of_le hns with h_eq | _
      · rw [sum_eq_zero fun _ _ ↦ ite_eq_right (by omega), h_eq, Nat.sub_self]; simp
      · dsimp only [G]; rw [show s + 1 - (n : ℕ) = s - (n : ℕ) + 1 by omega, gammaMinusHomog_succ,
          show ((s - (n : ℕ) + 1 : ℕ) : ℂ) = ((s - (n : ℕ) : ℕ) : ℂ) + 1 by push_cast; rfl,
          smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero _), mul_one,
          smul_sum, ← sum_subset (range_mono (by omega : s - (n : ℕ) + 1 ≤ s + 1)) fun j _ hn ↦
            ite_eq_right (by have := mem_range.not.mp hn; omega)]
        exact (sum_congr rfl fun j hj ↦ by have := mem_range.mp hj; rw [ite_eq_left (by omega),
          show s - j - n = s - n - j by omega]).symm
    rw [h1, h2, ← smul_add, ← add_smul, smul_smul, show (n : ℂ) + ((s + 1 - n : ℕ) : ℂ) =
      (s : ℂ) + 1 by exact_mod_cast Nat.add_sub_cancel' hns, smul_smul]
    congr 1; dsimp [a]; field_simp [Nat.cast_add_one_ne_zero s]
  · rw [ite_eq_right hns, sum_eq_zero (fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega)),
      sum_eq_zero (fun _ _ ↦ ite_eq_right (by omega)), add_zero, smul_zero]
/-- Positive bosonic modes commute with $\Gamma_+^{(r)}(t)$. -/
theorem alphaEnd_pos_comm_gammaPlusHomog (n : ℕ+) (t : ParamSeq) (r : ℕ) :
    alphaEnd (n : ℤ) * gammaPlusHomog t r = gammaPlusHomog t r * alphaEnd (n : ℤ) := by
  induction r using Nat.strong_induction_on with | _ r ih => ?_
  rcases r with _ | r; · simp
  rw [gammaPlusHomog_succ, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun j hj ↦ ?_); have := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have ha := lie_alphaEnd (n : ℤ) (j + 1 : ℤ)
  rw [ite_eq_right (by omega : (n : ℤ) + (j + 1 : ℤ) ≠ 0), Ring.lie_def, sub_eq_zero] at ha
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ha, mul_assoc, ih (r - j) (by omega), ← mul_assoc]
private lemma sum_range_swap_min {M : Type*} [AddCommMonoid M] (r s : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ range (r + 1), ∑ k ∈ range (min (r - j) s + 1), f j k) =
      ∑ k ∈ range (min r s + 1), ∑ j ∈ range (r - k + 1), f j k := by
  rw [sum_sigma', sum_sigma']; exact sum_bij (fun ⟨j, k⟩ _ ↦ ⟨k, j⟩)
    (fun ⟨j, k⟩ h ↦ by simp at h ⊢; omega) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun ⟨k, j⟩ h ↦ ⟨⟨j, k⟩, by simp at h ⊢; omega, rfl⟩) (fun _ _ ↦ rfl)
private lemma sum_range_double_ite {M : Type*} [AddCommMonoid M] (r s : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ range (r + 1), ∑ k ∈ range (min (r - j) s + 1), if k + j + 1 ≤ s then f j k else 0) =
      ∑ m ∈ range (min (r + 1) s), ∑ k ∈ range (m + 1), f (m - k) k := by
  simp_rw [← sum_filter]; rw [sum_sigma', sum_sigma']
  exact sum_bij (fun ⟨j, k⟩ _ ↦ ⟨k + j, k⟩) (fun ⟨j, k⟩ h ↦ by simp at h ⊢; omega)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; congr 1 <;> omega)
    (fun ⟨m, k⟩ h ↦ ⟨⟨m - k, k⟩, by simp at h ⊢; omega,
      congrArg (Sigma.mk · k) (by simp at h; omega)⟩)
    (fun ⟨j, k⟩ h ↦ by simp at h; dsimp only; rw [Nat.add_sub_cancel_left])
/-- Homogeneous vertex commutation identity: $\Gamma_+^{(r)}(t) \Gamma_-^{(s)}(t') =
\sum_{k=0}^{\min(r, s)} \gamma_k((n t_n t'_n)_n) \Gamma_-^{(s - k)}(t') \Gamma_+^{(r - k)}(t)$. -/
theorem gammaPlusHomog_mul_gammaMinusHomog (t t' : ParamSeq) (r s : ℕ) :
    gammaPlusHomog t r * gammaMinusHomog t' s =
      ∑ k ∈ range (min r s + 1), gammaCoeff k (fun n ↦ (n : ℂ) * t n * t' n) •
        (gammaMinusHomog t' (s - k) * gammaPlusHomog t (r - k)) := by
  let p : ParamSeq := fun n ↦ (n : ℂ) * t n * t' n; let gp := gammaPlusHomog t
  let gm := gammaMinusHomog t'; induction r using Nat.strong_induction_on with | _ r ih => ?_
  rcases r with _ | r; · simp
  rw [gammaPlusHomog_succ, smul_mul_assoc, sum_mul]
  let G m := gm (s - m) * gp (r + 1 - m)
  let f1 (j k : ℕ) := (((j + 1 : ℂ) * p (pn j)) * gammaCoeff k p) • G (k + j + 1)
  let f2 (j k : ℕ) := gammaCoeff k p • (((j + 1 : ℂ) * t (pn j)) •
    (gm (s - k) * (alphaEnd (j + 1 : ℤ) * gp (r - k - j))))
  have hterm j (hj : j ∈ range (r + 1)) : ((j + 1 : ℂ) * t (pn j)) •
      (alphaEnd (j + 1 : ℤ) * gp (r - j)) * gm s =
      ∑ k ∈ range (min (r - j) s + 1), ((if k + j + 1 ≤ s then f1 j k else 0) + f2 j k) := by
    have := Nat.lt_succ_iff.mp (mem_range.mp hj); have hpj : (pn j : ℕ) = j + 1 := rfl
    rw [smul_mul_assoc, mul_assoc, ih (r - j) (by omega), mul_sum, smul_sum]
    refine sum_congr rfl fun k hk ↦ ?_; have := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_smul_comm, smul_smul, mul_comm _ (gammaCoeff k p), ← smul_smul,
      show alphaEnd (j + 1 : ℤ) * (gm (s - k) * gp (r - j - k)) = ⁅alphaEnd (j + 1 : ℤ),
        gm (s - k)⁆ * gp (r - j - k) + gm (s - k) * (alphaEnd (j + 1 : ℤ) * gp (r - j - k)) by
        simp only [Ring.lie_def, sub_mul, mul_assoc, sub_add_cancel],
      smul_add, smul_add, show r - j - k = r - k - j by omega]; congr 1
    rw [show (j : ℤ) + 1 = ((pn j : ℕ) : ℤ) from rfl, lie_alphaEnd_gammaMinusHomog]
    by_cases hkjs : k + j + 1 ≤ s
    · rw [ite_eq_left (by omega : (pn j : ℕ) ≤ s - k), ite_eq_left hkjs, smul_mul_assoc,
        show s - k - (pn j : ℕ) = s - (k + j + 1) by omega,
        show r - k - j = r + 1 - (k + j + 1) by omega, smul_smul, smul_smul]
      exact congrArg (· • G (k + j + 1)) (by dsimp [p, pn]; push_cast; ring)
    · rw [ite_eq_right (by omega : ¬ (pn j : ℕ) ≤ s - k), ite_eq_right hkjs]; simp
  have h1 : (∑ m ∈ range (min (r + 1) s), ∑ k ∈ range (m + 1), f1 (m - k) k) =
      ∑ m ∈ range (min (r + 1) s + 1), (if m = 0 then (0 : ℂ) else m * gammaCoeff m p) • G m := by
    dsimp only [f1]; rw [sum_range_succ', ite_eq_left rfl, zero_smul, add_zero]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [ite_eq_right (Nat.succ_ne_zero m), sum_congr rfl fun k hk ↦ by
        rw [show k + (m - k) + 1 = m + 1 by have := Nat.lt_succ_iff.mp (mem_range.mp hk); omega],
      ← sum_smul]; congr 1
    rw [← sum_range_reflect (fun x ↦ (((m - x : ℕ) : ℂ) + 1) * p (pn (m - x)) * gammaCoeff x p)
      (m + 1), gammaCoeff_succ]; push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero m), one_mul]
    exact sum_congr rfl fun j hj ↦ by simp only [Nat.sub_sub_self (Nat.lt_succ_iff.mp
      (mem_range.mp hj)), pn]
  have h2 : (∑ k ∈ range (min r s + 1), ∑ j ∈ range (r - k + 1), f2 j k) = ∑ m ∈ range
      (min (r + 1) s + 1), (if m ≤ r then ((r + 1 - m : ℕ) : ℂ) * gammaCoeff m p else 0) • G m := by
    have hin k (hk : k ∈ range (min r s + 1)) : (∑ j ∈ range (r - k + 1), f2 j k) =
        (((r + 1 - k : ℕ) : ℂ) * gammaCoeff k p) • G k := by
      dsimp only [f2]; have := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans (min_le_left _ _)
      rw [sum_congr rfl (fun _ _ ↦ by rw [← mul_smul_comm]), ← smul_sum, ← mul_sum]
      have hs := congrArg ((((r - k : ℕ) : ℂ) + 1) • ·) (gammaPlusHomog_succ t (r - k))
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero _), one_smul] at hs
      rw [← hs, mul_smul_comm, smul_smul]; dsimp only [G]
      rw [show r + 1 - k = r - k + 1 by omega]; exact congrArg (· • _) (by push_cast; ring)
    rw [sum_congr rfl hin, ← sum_subset (range_mono (Nat.succ_le_succ
        (le_min ((min_le_left r s).trans (Nat.le_succ _)) (min_le_right r s)))) fun m hm hn ↦ by
          have := Nat.lt_succ_iff.mp (mem_range.mp hm); have := not_lt.mp (mem_range.not.mp hn)
          rw [ite_eq_right (by omega), zero_smul]]
    exact sum_congr rfl fun m hm ↦ ite_eq_left ((Nat.lt_succ_iff.mp (mem_range.mp hm)).trans
      (min_le_left _ _)) ▸ rfl
  rw [sum_congr rfl hterm]; simp_rw [sum_add_distrib]
  rw [sum_range_double_ite, sum_range_swap_min, h1, h2, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_r := (Nat.lt_succ_iff.mp (mem_range.mp hm)).trans (min_le_left (r + 1) s)
  rw [← add_smul, smul_smul]; refine congrArg (· • G m) ?_
  rw [show (if m = 0 then (0 : ℂ) else (m : ℂ) * gammaCoeff m p) +
      (if m ≤ r then ((r + 1 - m : ℕ) : ℂ) * gammaCoeff m p else 0) = ((r : ℂ) + 1) * gammaCoeff m p
    by split_ifs with hm0 hmr <;> try omega
       · subst hm0; simp
       · rw [← add_mul]; exact congrArg (· * _) (by exact_mod_cast Nat.add_sub_cancel' hm_r)
       · rw [show m = r + 1 by omega]; push_cast; simp,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero r), one_mul]

/-! ### 3. Square-summability and general analytic skew-Cauchy identity -/

private lemma gp_v0_coord (q : ParamSeq) (d : ℕ) (α κ : YoungDiagram) (c' : ℤ) :
    gammaPlusHomog q d (fermBasis ℂ (mayaOfShiftedYoung 0 α)) (mayaOfShiftedYoung c' κ) =
      if c' = 0 ∧ α.card = κ.card + d then skewSchurSpec κ α q else 0 := by
  rw [← fp_fb_l, fockPairing_comm, fockPairing_gammaPlusHomog_left, fp_fb_l,
    gammaMinusHomog_mayaOfShiftedYoung_coord]
private lemma sum_partition_skewSchurSpec_mul (t t' : ParamSeq) (μ ν : YoungDiagram) (N : ℕ) :
    (∑ lam : N.Partition, skewSchurSpec μ (YoungDiagram.ofPartition lam) t *
      skewSchurSpec ν (YoungDiagram.ofPartition lam) t') = ∑ κ ∈ μ.subdiagrams ∩ ν.subdiagrams,
      (if μ.card + ν.card - κ.card ≤ N then gammaCoeff (N + κ.card - μ.card - ν.card)
        (fun k ↦ (k : ℂ) * t k * t' k) else 0) * (skewSchurSpec κ μ t' * skewSchurSpec κ ν t) := by
  let p : ParamSeq := fun k ↦ (k : ℂ) * t k * t' k; let v α := fermBasis ℂ (mayaOfShiftedYoung 0 α)
  by_cases hN : μ.card ≤ N ∧ ν.card ≤ N
  · obtain ⟨hμN, hνN⟩ := hN; let r := N - μ.card; let s := N - ν.card
    have hp1 : fockPairing (fockToHilbert (gammaMinusHomog t r (v μ))) (fockToHilbert
        (gammaMinusHomog t' s (v ν))) = ∑ lam : N.Partition, skewSchurSpec μ
        (YoungDiagram.ofPartition lam) t * skewSchurSpec ν (YoungDiagram.ofPartition lam) t' := by
      rw [gammaMinusHomog_mayaOfShiftedYoung_apply, Nat.add_sub_cancel' hμN, map_sum, fp_sum_l]
      exact sum_congr rfl fun lam _ ↦ by rw [map_smul, fp_smul_l, fp_fb_l,
        gammaMinusHomog_mayaOfShiftedYoung_coord, Nat.add_sub_cancel' hνN,
        YoungDiagram.card_ofPartition, ite_eq_left ⟨rfl, rfl⟩]
    rw [← hp1, fockPairing_comm, ← fockPairing_gammaPlusHomog_left, ← mul_apply_eq_comp,
      gammaPlusHomog_mul_gammaMinusHomog, LinearMap.sum_apply, map_sum, fp_sum_l]
    simp_rw [LinearMap.smul_apply, map_smul, fp_smul_l]
    have hst k (hk : k ∈ range (min r s + 1)) : fockPairing (fockToHilbert ((gammaMinusHomog t'
        (s - k) * gammaPlusHomog t (r - k)) (v ν))) (fockToHilbert (v μ)) =
        ∑ κ ∈ μ.subdiagrams ∩ ν.subdiagrams, (if κ.card + N = μ.card + ν.card + k then
          skewSchurSpec κ μ t' * skewSchurSpec κ ν t else 0) := by
      have hk_le := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [mul_apply_eq_comp, fockPairing_comm, ← fockPairing_gammaPlusHomog_left, fockPairing_def,
        tsum_eq_sum (s := (μ.subdiagrams ∩ ν.subdiagrams).image (mayaOfShiftedYoung 0)) (fun S hS ↦
          by obtain ⟨c', κ, rfl⟩ := eqMaya S
             rw [fockToHilbert_apply_eval, fockToHilbert_apply_eval, gp_v0_coord, gp_v0_coord]
             by_cases hc : c' = 0
             · subst hc; by_cases hm : κ ∈ μ.subdiagrams
               · simp [skewNMem (fun hν ↦ hS (mem_image_of_mem _ (mem_inter.mpr ⟨hm, hν⟩)))]
               · simp [skewNMem hm]
             · simp [hc]), sum_image fun _ _ _ _ h ↦ (mayaOfShiftedYoung_inj.mp h).2]
      refine sum_congr rfl fun κ hκ ↦ ?_; dsimp only [r, s] at hk_le ⊢
      have := card_le_sub (mem_inter.mp hκ).1; have := card_le_sub (mem_inter.mp hκ).2
      rw [fockToHilbert_apply_eval, fockToHilbert_apply_eval, gp_v0_coord, gp_v0_coord]
      split_ifs <;> first | rfl | (simp; done) | (exfalso; omega)
    rw [sum_congr rfl fun k hk ↦ congrArg (gammaCoeff k p * ·) (hst k hk)]
    simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun κ hκ ↦ ?_
    have := card_le_sub (mem_inter.mp hκ).1; have := card_le_sub (mem_inter.mp hκ).2
    by_cases hmN : μ.card + ν.card - κ.card ≤ N
    · rw [ite_eq_left hmN, sum_eq_single (N + κ.card - μ.card - ν.card)
        (fun _ _ _ ↦ by rw [ite_eq_right (by omega), mul_zero])
        (fun hn ↦ absurd (mem_range.mpr (by dsimp [r, s]; omega)) hn), ite_eq_left (by omega)]
    · rw [ite_eq_right hmN, zero_mul, sum_eq_zero fun _ hk ↦ by
        have := mem_range.mp hk; rw [ite_eq_right (by omega), mul_zero]]
  · rw [not_and_or] at hN
    have hz (α : YoungDiagram) (hα : ¬ α.card ≤ N) (lam : N.Partition) (q : ParamSeq) :
        skewSchurSpec α (YoungDiagram.ofPartition lam) q = 0 := skewSchurSpec_eq_zero_of_not_le
      (fun hle ↦ hα <| by simpa using card_le_card (YoungDiagram.cells_subset_iff.mpr hle)) q
    rw [sum_eq_zero fun lam _ ↦ by rcases hN with h | h <;> simp [hz _ h], sum_eq_zero fun κ hκ ↦ by
      have := card_le_sub (mem_inter.mp hκ).1; have := card_le_sub (mem_inter.mp hκ).2
      rw [ite_eq_right (by omega), zero_mul]]
private lemma hasSum_gammaCoeff_zPartFn {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    HasSum (fun r : ℕ ↦ gammaCoeff r fun k ↦ (k : ℂ) * t k * t' k) (zPartFn t t') := by
  let p : ParamSeq := fun k ↦ (k : ℂ) * t k * t' k; let ρ : ℝ := (1 + min R₁ R₂) / 2
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith [lt_min ht.1 ht'.1]
  obtain ⟨C₂, hC₂0, hbd₂⟩ := norm_le_of_hasAnalyticRadius ht'
  have hp : HasAnalyticRadius p ρ := ⟨hρ1, ((summable_nat_mul_norm_pow_of_hasAnalyticRadius ht
      (by linarith : 0 ≤ ρ) (by dsimp [ρ]; linarith [ht.1, min_le_left R₁ R₂])).mul_left
      C₂).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    have hle : ‖t' n‖ ≤ C₂ := (hbd₂ n).trans (mul_le_of_le_one_right hC₂0
      (by simpa using zpow_le_zpow_right₀ ht'.1.le (by omega : -(n : ℤ) ≤ 0)))
    rw [norm_mul, norm_mul, Complex.norm_natCast]; exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by positivity)) (pow_nonneg (one_pos.trans hρ1).le
        _)).trans_eq (by ring)⟩
  have hg := hasSum_gammaCoeff hp (by rw [norm_one]; linarith [hp.1])
  simp only [one_pow, mul_one] at hg
  have hgz : gammaFn 1 p = zPartFn t t' := by
    rw [gammaFn_def, zPartFn_def]; exact congrArg _ (tsum_congr fun _ ↦ by simp [p])
  rwa [hgz] at hg
/-- Square-summability $\sum_{\lambda \in \mathbb{Y}} \|s_{\lambda \setminus \mu}(t')\|^2
< \infty$. -/
theorem summable_norm_skewSchurSpec_sq {t' : ParamSeq} {R₂ : ℝ}
    (ht' : HasAnalyticRadius t' R₂) (μ : YoungDiagram) :
    Summable (fun lam : YoungDiagram ↦ ‖skewSchurSpec μ lam t'‖ ^ 2) := by
  refine ((summable_diagSkewSum (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ht').mul_left
    (2 ^ μ.card)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun lam ↦ ?_
  by_cases h : μ ∈ lam.subdiagrams
  · have hle := single_le_sum (f := fun κ ↦ (1 / 2 : ℝ) ^ κ.card * ‖skewSchurSpec κ lam t'‖ ^ 2)
      (fun _ _ ↦ by positivity) h; rw [← diagSkewSum_def] at hle
    exact (le_of_eq (by rw [← mul_assoc, ← mul_pow]; norm_num)).trans
      (mul_le_mul_of_nonneg_left hle (by positivity))
  · rw [skewNMem h, norm_zero, sq, zero_mul]
    exact mul_nonneg (by positivity)
      (by rw [diagSkewSum_def]; exact sum_nonneg fun _ _ ↦ by positivity)
private lemma hasAnalyticRadius_scaleParam {t : ParamSeq} {R r : ℝ} (ht : HasAnalyticRadius t R)
    (hr0 : 0 < r) (hrR : r < R) : HasAnalyticRadius (scaleParam (r : ℂ) t) (R / r) := by
  rw [hasAnalyticRadius_def] at ht ⊢; refine ⟨(one_lt_div hr0).mpr hrR, ht.2.congr fun n ↦ ?_⟩
  rw [scaleParam_apply, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le,
    mul_right_comm (r ^ (n : ℕ)), ← mul_pow, mul_div_cancel₀ _ hr0.ne', mul_comm]
private lemma norm_skewSchurSpec_scale_mul {μ lam : YoungDiagram} {t' : ParamSeq} {r : ℝ}
    (hr : 0 < r) : ‖skewSchurSpec μ lam t'‖ * r ^ lam.card =
      r ^ μ.card * ‖skewSchurSpec μ lam (scaleParam (r : ℂ) t')‖ := by
  by_cases hle : μ ≤ lam
  · rw [skewSchurSpec_scaleParam, norm_mul, norm_pow, Complex.norm_of_nonneg hr.le, ← mul_assoc,
      ← pow_add, Nat.add_sub_of_le (card_le_card (YoungDiagram.cells_subset_iff.mpr hle)), mul_comm]
  · simp [skewSchurSpec_eq_zero_of_not_le hle]
private lemma norm_skewSchurSpec_scale_sq {μ lam : YoungDiagram} {t' : ParamSeq} {r : ℝ}
    (hr : 0 < r) : ‖skewSchurSpec μ lam t'‖ ^ 2 * r ^ (2 * lam.card) =
      r ^ (2 * μ.card) * ‖skewSchurSpec μ lam (scaleParam (r : ℂ) t')‖ ^ 2 := by
  rw [pow_mul', ← mul_pow, norm_skewSchurSpec_scale_mul hr, mul_pow, ← pow_mul']
/-- Exponential decay summability $\sum_{\lambda \in \mathbb{Y}} \|s_{\lambda \setminus \mu}(t')\|
\rho^{|\lambda|} < \infty$ for $1 \le \rho < R_2$. -/
theorem summable_norm_skewSchurSpec_mul_pow {t' : ParamSeq} {R₂ ρ : ℝ}
    (ht' : HasAnalyticRadius t' R₂) (hρ1 : 1 ≤ ρ) (hρR₂ : ρ < R₂) (μ : YoungDiagram) :
    Summable (fun lam : YoungDiagram ↦ ‖skewSchurSpec μ lam t'‖ * ρ ^ lam.card) := by
  obtain ⟨r, hρr, hrR₂⟩ := exists_between hρR₂; have hr0 : 0 < r := by linarith
  have hq1 : (ρ / r) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hr0).mpr hρr) two_ne_zero
  refine (((summable_norm_skewSchurSpec_sq (hasAnalyticRadius_scaleParam ht' hr0 hrR₂) μ).add
    (summable_pow_card_youngDiagram (sq_nonneg _) hq1)).mul_left (1 / 2 : ℝ)).mul_left
      (r ^ μ.card) |>.of_nonneg_of_le (fun _ ↦ by positivity) fun lam ↦ ?_
  have hprod : ‖skewSchurSpec μ lam t'‖ * ρ ^ lam.card = r ^ μ.card *
      (‖skewSchurSpec μ lam (scaleParam (r : ℂ) t')‖ * (ρ / r) ^ lam.card) := by
    rw [← mul_assoc, ← norm_skewSchurSpec_scale_mul hr0, mul_assoc, div_pow]
    field_simp [pow_ne_zero _ hr0.ne']
  have ham := two_mul_le_add_sq ‖skewSchurSpec μ lam (scaleParam (r : ℂ) t')‖ ((ρ / r) ^ lam.card)
  rw [show ((ρ / r) ^ lam.card) ^ 2 = ((ρ / r) ^ 2) ^ lam.card by
    rw [← pow_mul, ← pow_mul, mul_comm]] at ham
  rw [hprod]; exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0.le _)
/-- Absolute summability $\sum_{\lambda \in \mathbb{Y}} \|s_{\lambda \setminus \mu}(t)\|
\|s_{\lambda \setminus \nu}(t')\| < \infty$. -/
theorem summable_norm_skewSchurSpec_mul {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (μ ν : YoungDiagram) :
    Summable (fun lam : YoungDiagram ↦ ‖skewSchurSpec μ lam t‖ * ‖skewSchurSpec ν lam t'‖) :=
  (((summable_norm_skewSchurSpec_sq ht μ).add (summable_norm_skewSchurSpec_sq ht' ν)).mul_left
    (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun lam ↦ by
    linarith [two_mul_le_add_sq ‖skewSchurSpec μ lam t‖ ‖skewSchurSpec ν lam t'‖]
/-- General analytic skew-Cauchy identity:
$\sum_{\lambda \in \mathbb{Y}} s_{\lambda \setminus \mu}(t) s_{\lambda \setminus \nu}(t') =
Z_{t,t'} \sum_{\kappa \subseteq \mu \cap \nu} s_{\mu \setminus \kappa}(t')
s_{\nu \setminus \kappa}(t)$. -/
theorem hasSum_skewSchurSpec_mul {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (μ ν : YoungDiagram) :
    HasSum (fun lam : YoungDiagram ↦ skewSchurSpec μ lam t * skewSchurSpec ν lam t')
      (zPartFn t t' * ∑ κ ∈ μ.subdiagrams ∩ ν.subdiagrams,
        skewSchurSpec κ μ t' * skewSchurSpec κ ν t) := by
  have hs : Summable fun lam ↦ skewSchurSpec μ lam t * skewSchurSpec ν lam t' :=
    .of_norm ((summable_norm_skewSchurSpec_mul ht ht' μ ν).congr fun _ ↦ (norm_mul _ _).symm)
  have hσ := ((((Equiv.sigmaCongrRight fun _ ↦ YoungDiagram.equivPartition.symm).trans
    (Equiv.sigmaFiberEquiv YoungDiagram.card)).hasSum_iff.mpr hs.hasSum).sigma fun _ ↦
      hasSum_fintype _).congr_fun fun N ↦ (sum_partition_skewSchurSpec_mul t t' μ ν N).symm
  have hr : HasSum (fun N ↦ ∑ κ ∈ μ.subdiagrams ∩ ν.subdiagrams, (if μ.card + ν.card - κ.card ≤ N
      then gammaCoeff (N + κ.card - μ.card - ν.card) (fun k ↦ (k : ℂ) * t k * t' k) else 0) *
      (skewSchurSpec κ μ t' * skewSchurSpec κ ν t)) (zPartFn t t' *
      ∑ κ ∈ μ.subdiagrams ∩ ν.subdiagrams, skewSchurSpec κ μ t' * skewSchurSpec κ ν t) := by
    rw [mul_sum]; refine hasSum_sum fun κ hκ ↦ ?_
    have := card_le_sub (mem_inter.mp hκ).1; let m := μ.card + ν.card - κ.card
    have hg : HasSum (fun N ↦ if m ≤ N then gammaCoeff (N - m) (fun k ↦ (k : ℂ) * t k * t' k)
        else 0) (zPartFn t t') := by
      have h0 : zPartFn t t' + ∑ i ∈ range m, (if m ≤ i then gammaCoeff (i - m)
          (fun k ↦ (k : ℂ) * t k * t' k) else 0) = zPartFn t t' := by
        rw [sum_eq_zero fun i hi ↦ ite_eq_right (Nat.not_le.mpr (mem_range.mp hi)), add_zero]
      exact h0 ▸ (hasSum_nat_add_iff m).mp ((hasSum_gammaCoeff_zPartFn ht ht').congr_fun fun k ↦
        by rw [ite_eq_left (Nat.le_add_left m k), Nat.add_sub_cancel])
    refine (hg.mul_right _).congr_fun fun N ↦ ?_; by_cases hmN : m ≤ N
    · rw [ite_eq_left hmN, ite_eq_left hmN, show N + κ.card - μ.card - ν.card = N - m by
        dsimp [m]; omega]
    · rw [ite_eq_right hmN, ite_eq_right hmN]
  exact hσ.unique hr ▸ hs.hasSum

/-! ### 4. Analytic $\Gamma_-(t')$, exponential energy decay, and $\tilde{\tau}_n$ -/

/-- Analytic negative vertex action $\Gamma_-(t') v_S \in \Lambda^{\frac{\infty}{2}}(\mathbb{Z}')$
(totalized to `0` when `t'` has no analyticity radius `> 1`). -/
noncomputable def gammaMinusBasis (t' : ParamSeq) (S : MayaState) : WedgeHilbert :=
  @dite WedgeHilbert (∃ R, HasAnalyticRadius t' R) (Classical.propDecidable _)
    (fun h ↦ ⟨fun S' ↦ if S.charge = (mayaStateEquivIntProdYoung S').1 then
        skewSchurSpec (mayaStateEquivIntProdYoung S).2 (mayaStateEquivIntProdYoung S').2 t'
      else 0, (memℓp_gen_iff (by norm_num)).mpr <|
        mayaStateEquivIntProdYoung.symm.summable_iff.mp <| ((summ_fst S.charge fun lam ↦
          ‖skewSchurSpec (mayaStateEquivIntProdYoung S).2 lam t'‖ ^ 2).mpr
          (summable_norm_skewSchurSpec_sq h.choose_spec _)).congr fun p ↦ by
            simp only [Function.comp_apply, eSymm, eMaya]; split_ifs <;> norm_num⟩) (fun _ ↦ 0)
/-- Coordinate formula for $\Gamma_-(t') v_S$ when `t'` has analytic radius `R`. -/
theorem gammaMinusBasis_apply {t' : ParamSeq} {R : ℝ} (ht' : HasAnalyticRadius t' R)
    (S S' : MayaState) : gammaMinusBasis t' S S' =
      if S.charge = (mayaStateEquivIntProdYoung S').1 then
        skewSchurSpec (mayaStateEquivIntProdYoung S).2 (mayaStateEquivIntProdYoung S').2 t'
      else 0 := by
  have h : ∃ R, HasAnalyticRadius t' R := ⟨R, ht'⟩; rw [gammaMinusBasis]; simp only [h, ↓reduceDIte]

/-- Evaluation of $\Gamma_-(t') v_S$ at a charge-shifted Young-diagram Maya state. -/
theorem gammaMinusBasis_eval {t' : ParamSeq} {R : ℝ} (ht' : HasAnalyticRadius t' R)
    (S : MayaState) (c : ℤ) (lam : YoungDiagram) :
    gammaMinusBasis t' S (mayaOfShiftedYoung c lam) =
      if S.charge = c then skewSchurSpec (mayaStateEquivIntProdYoung S).2 lam t' else 0 := by
  rw [gammaMinusBasis_apply ht', eMaya]

/-- Coordinate of $\Gamma_-(t') v_{\mathfrak{S}_c(\mu)}$ at $\mathfrak{S}_{c'}(\lambda)$. -/
theorem gammaMinusBasis_mayaOfShiftedYoung_eval {t' : ParamSeq} {R : ℝ}
    (ht' : HasAnalyticRadius t' R) (c c' : ℤ) (μ lam : YoungDiagram) :
    gammaMinusBasis t' (mayaOfShiftedYoung c μ) (mayaOfShiftedYoung c' lam) =
      if c = c' then skewSchurSpec μ lam t' else 0 := by
  rw [gammaMinusBasis_eval ht', mayaOfShiftedYoung_charge, eMaya]

private lemma gmE {t' : ParamSeq} {R : ℝ} (h : HasAnalyticRadius t' R) (c c' : ℤ)
    (μ lam : YoungDiagram) : gammaMinusBasis t' (mayaOfShiftedYoung c μ)
      (mayaOfShiftedYoung c' lam) = if c = c' then skewSchurSpec μ lam t' else 0 :=
  gammaMinusBasis_mayaOfShiftedYoung_eval h c c' μ lam

/-- At $t' = 0$, $\Gamma_-(0)$ acts as the identity on basis vectors $v_S$. -/
@[simp, grind =] theorem gammaMinusBasis_zero (S : MayaState) :
    gammaMinusBasis 0 S = wedgeBasis S := by
  ext S'; obtain ⟨c, lam, rfl⟩ := eqMaya S'; obtain ⟨c₀, μ₀, rfl⟩ := eqMaya S
  rw [gmE (hasAnalyticRadius_zero one_lt_two), wedgeBasis_apply, skewSchurSpec_zero]
  simp only [mayaOfShiftedYoung_inj]
  by_cases hc : c₀ = c <;> by_cases hl : μ₀ = lam <;> simp [hc, hl] <;> tauto

/-- Dressed charged vacuum vector $\Gamma_-(t') v_n$. -/
noncomputable def gammaMinusVac (t' : ParamSeq) (n : ℤ) : WedgeHilbert :=
  gammaMinusBasis t' (chargeVacuum n)
lemma gammaMinusVac_def (t' : ParamSeq) (n : ℤ) :
    gammaMinusVac t' n = gammaMinusBasis t' (chargeVacuum n) := by rfl

/-- Coordinate formula for the dressed charged vacuum $\Gamma_-(t') v_n$ at
$\mathfrak{S}_c(\lambda)$. -/
theorem gammaMinusVac_apply {t' : ParamSeq} {R : ℝ} (ht' : HasAnalyticRadius t' R)
    (n c : ℤ) (lam : YoungDiagram) :
    gammaMinusVac t' n (mayaOfShiftedYoung c lam) = if c = n then schurSpec lam t' else 0 := by
  rw [gammaMinusVac_def, ← mayaOfShiftedYoung_bot, gmE ht', skewSchurSpec_bot]
  by_cases hcn : c = n <;> simp [hcn, Ne.symm]

/-- At $t' = 0$, the dressed charged vacuum reduces to `vacuumVec n`. -/
@[simp, grind =] theorem gammaMinusVac_zero (n : ℤ) : gammaMinusVac 0 n = vacuumVec n := by
  rw [gammaMinusVac_def, gammaMinusBasis_zero, vacuumVec_def]

/-- Linear extension of $\Gamma_-(t')$ from `FermionFock ℂ` to `WedgeHilbert`. -/
noncomputable def gammaMinusFock (t' : ParamSeq) : FermionFock ℂ →ₗ[ℂ] WedgeHilbert :=
  Finsupp.linearCombination ℂ (gammaMinusBasis t')
lemma gammaMinusFock_def (t' : ParamSeq) :
    gammaMinusFock t' = Finsupp.linearCombination ℂ (gammaMinusBasis t') := by rfl

/-- Evaluation of `gammaMinusFock t'` on a Fock basis element `fermBasis ℂ S`. -/
@[simp, grind =] theorem gammaMinusFock_fermBasis (t' : ParamSeq) (S : MayaState) :
    gammaMinusFock t' (fermBasis ℂ S) = gammaMinusBasis t' S := by
  rw [gammaMinusFock_def, fermBasis_def, Finsupp.linearCombination_single, one_smul]

/-- At $t' = 0$, `gammaMinusFock 0` agrees with the embedding `fockToHilbert`. -/
@[simp, grind =] theorem gammaMinusFock_zero (x : FermionFock ℂ) :
    gammaMinusFock 0 x = fockToHilbert x :=
  congrArg (fun L : FermionFock ℂ →ₗ[ℂ] WedgeHilbert ↦ L x) (Finsupp.lhom_ext fun _ _ ↦ by
    rw [gammaMinusFock_def, fockToHilbert_def, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, gammaMinusBasis_zero])

/-- Skew-Cauchy pairing between two analytic negative vertex basis vectors. -/
theorem fockPairing_gammaMinusBasis {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁)
    (ht' : HasAnalyticRadius t' R₂) (c c' : ℤ) (ν μ : YoungDiagram) :
    fockPairing (gammaMinusBasis t' (mayaOfShiftedYoung c ν))
        (gammaMinusBasis t (mayaOfShiftedYoung c' μ)) = if c = c' then zPartFn t t' *
      ∑ κ ∈ μ.subdiagrams ∩ ν.subdiagrams, skewSchurSpec κ μ t' * skewSchurSpec κ ν t else 0 := by
  rw [fockPairing_def, ← mayaStateEquivIntProdYoung.symm.tsum_eq]
  by_cases hcc : c = c'
  · subst hcc; rw [ite_eq_left rfl, ← (hasSum_skewSchurSpec_mul ht ht' μ ν).tsum_eq, ← tsum_fst c]
    exact tsum_congr fun p ↦ by
      dsimp only; rw [eSymm, gmE ht', gmE ht]; by_cases h : c = p.1 <;> simp [h, mul_comm]
  · rw [ite_eq_right hcc]; refine (tsum_congr fun p ↦ ?_).trans tsum_zero
    dsimp only; rw [eSymm, gmE ht', gmE ht]
    by_cases h1 : c = p.1; · simp [← h1, Ne.symm hcc]
    · simp [h1]

/-- Vacuum specialization $\langle\!\langle \Gamma_-(t') v_n, \Gamma_-(t) v_m \rangle\!\rangle
= \delta_{m,n} Z_{t,t'}$. -/
theorem fockPairing_gammaMinusVac {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁)
    (ht' : HasAnalyticRadius t' R₂) (n m : ℤ) :
    fockPairing (gammaMinusVac t' n) (gammaMinusVac t m) = if m = n then zPartFn t t' else 0 := by
  rw [gammaMinusVac_def, gammaMinusVac_def, ← mayaOfShiftedYoung_bot, ← mayaOfShiftedYoung_bot,
    fockPairing_gammaMinusBasis ht ht' n m ⊥ ⊥]; simp [eq_comm]

/-- Exponential energy decay predicate for `u : WedgeHilbert`: `1 < ρ` and
$\sum_S \|u(S)\| \rho^{H_0(S)} < \infty$. -/
def HasExpEnergyDecay (u : WedgeHilbert) (ρ : ℝ) : Prop :=
  1 < ρ ∧ Summable (fun S : MayaState ↦ ‖u S‖ * ρ ^ (mayaEnergy S))
lemma hasExpEnergyDecay_def (u : WedgeHilbert) (ρ : ℝ) : HasExpEnergyDecay u ρ =
    (1 < ρ ∧ Summable (fun S : MayaState ↦ ‖u S‖ * ρ ^ (mayaEnergy S))) := by rfl
/-- Equivalence expanding `HasExpEnergyDecay u ρ` into `1 < ρ` and weighted summability. -/
@[grind =] theorem hasExpEnergyDecay_iff (u : WedgeHilbert) (ρ : ℝ) :
    HasExpEnergyDecay u ρ ↔ 1 < ρ ∧ Summable (fun S : MayaState ↦ ‖u S‖ * ρ ^ (mayaEnergy S)) :=
  Iff.rfl

/-- Every basis vector `wedgeBasis S` has exponential energy decay for any `ρ > 1`. -/
theorem hasExpEnergyDecay_wedgeBasis {ρ : ℝ} (hρ : 1 < ρ) (S : MayaState) :
    HasExpEnergyDecay (wedgeBasis S) ρ := ⟨hρ, summable_of_ne_finset_zero (s := {S}) fun _ h ↦ by
  rw [mem_singleton] at h; simp [wedgeBasis_apply, h]⟩

/-- Exponential energy decay is monotone in the decay base `ρ' ≤ ρ` with `1 < ρ'`. -/
theorem hasExpEnergyDecay_mono {u : WedgeHilbert} {ρ ρ' : ℝ} (hu : HasExpEnergyDecay u ρ)
    (hρ' : 1 < ρ') (hle : ρ' ≤ ρ) : HasExpEnergyDecay u ρ' :=
  ⟨hρ', hu.2.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (by linarith) _)) fun S ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hle (mayaEnergy_nonneg S)) (norm_nonneg _)⟩

/-- Exponential energy decay is closed under vector addition. -/
theorem hasExpEnergyDecay_add {u v : WedgeHilbert} {ρ : ℝ} (hu : HasExpEnergyDecay u ρ)
    (hv : HasExpEnergyDecay v ρ) : HasExpEnergyDecay (u + v) ρ :=
  ⟨hu.1, (hu.2.add hv.2).of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (by linarith [hu.1]) _)) fun S ↦ by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.rpow_nonneg (by linarith [hu.1]) _)⟩

/-- Exponential energy decay is closed under scalar multiplication. -/
theorem hasExpEnergyDecay_smul {u : WedgeHilbert} {ρ : ℝ} (a : ℂ) (hu : HasExpEnergyDecay u ρ) :
    HasExpEnergyDecay (a • u) ρ := ⟨hu.1, (hu.2.mul_left ‖a‖).congr fun S ↦ by
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]⟩

/-- Every finite Fock vector `fockToHilbert x` has exponential energy decay for any `ρ > 1`. -/
theorem hasExpEnergyDecay_fockToHilbert {ρ : ℝ} (hρ : 1 < ρ) (x : FermionFock ℂ) :
    HasExpEnergyDecay (fockToHilbert x) ρ := ⟨hρ, summable_of_ne_finset_zero (s := x.support)
  fun _ h ↦ by rw [fockToHilbert_apply_eval, Finsupp.notMem_support_iff.mp h, norm_zero, zero_mul]⟩

/-- Exponential energy decay of `gammaMinusBasis t' S` for `1 < ρ < R`. -/
theorem hasExpEnergyDecay_gammaMinusBasis {t' : ParamSeq} {R ρ : ℝ}
    (ht' : HasAnalyticRadius t' R) (hρ1 : 1 < ρ) (hρR : ρ < R) (S : MayaState) :
    HasExpEnergyDecay (gammaMinusBasis t' S) ρ := by
  refine ⟨hρ1, mayaStateEquivIntProdYoung.symm.summable_iff.mp ?_⟩
  refine ((summ_fst S.charge fun lam ↦ ρ ^ ((S.charge : ℝ) ^ 2 / 2) *
      (‖skewSchurSpec (mayaStateEquivIntProdYoung S).2 lam t'‖ * ρ ^ lam.card)).mpr
    ((summable_norm_skewSchurSpec_mul_pow ht' hρ1.le hρR _).mul_left _)).congr fun p ↦ ?_
  simp only [Function.comp_apply, eSymm, gammaMinusBasis_eval ht', meM]
  split_ifs with hc; · rw [← hc, Real.rpow_add (by linarith), Real.rpow_natCast]; ring
  · simp

private lemma tsum_norm_skewSchurSpec_sq_scale_le {t' : ParamSeq} {R ρ r : ℝ}
    (ht' : HasAnalyticRadius t' R) (hρ1 : 1 < ρ) (hr1 : 1 ≤ r) (hr2 : r ^ 2 < ρ) (hrR : r < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ : YoungDiagram, (∑' lam : YoungDiagram,
      ‖skewSchurSpec μ lam t'‖ ^ 2 * r ^ (2 * lam.card)) ≤ M * ρ ^ (2 * μ.card) := by
  have ⟨hr0, hρ0⟩ : 0 < r ∧ 0 < ρ := ⟨by linarith, by linarith⟩
  let s' := scaleParam (r : ℂ) t'; have hs' := hasAnalyticRadius_scaleParam ht' hr0 hrR
  let Z := ‖zPartFn s' fun k ↦ star (s' k)‖; let q := (r ^ 2 / ρ) ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hρ0).mpr hr2) two_ne_zero
  have hdiag := summable_diagSkewSum hq0 hq1 ht'; let D := ∑' ν, diagSkewSum q t' ν
  have hdn ν : 0 ≤ diagSkewSum q t' ν := by
    rw [diagSkewSum_def]; exact sum_nonneg fun _ _ ↦ by positivity
  refine ⟨Z * D, mul_nonneg (norm_nonneg _) (tsum_nonneg hdn), fun μ ↦ ?_⟩
  have hZ : (∑' lam, ‖skewSchurSpec μ lam s'‖ ^ 2) ≤
      Z * ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ s'‖ ^ 2 := by
    have h := congrArg norm (hasSum_skewSchurSpec_mul hs' (hasAnalyticRadius_star hs') μ μ).tsum_eq
    rw [tsum_congr fun lam ↦ skewSchurSpec_mul_star μ lam s', ← Complex.ofReal_tsum,
      Complex.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _), norm_mul, inter_self,
      sum_congr rfl (fun κ _ ↦ (mul_comm _ _).trans (skewSchurSpec_mul_star κ μ s')),
      ← Complex.ofReal_sum, Complex.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
    exact h.le
  have hD : r ^ (4 * μ.card) * ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t'‖ ^ 2 ≤
      D * ρ ^ (2 * μ.card) := by
    have hsub : q ^ μ.card * ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t'‖ ^ 2 ≤
        diagSkewSum q t' μ := by
      rw [mul_sum, diagSkewSum_def]; exact sum_le_sum fun κ hκ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq0 hq1.le (card_le_sub hκ)) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right (hsub.trans (hdiag.le_tsum μ fun ν _ ↦ hdn ν))
      (pow_nonneg hρ0.le (2 * μ.card))
    rwa [mul_right_comm, show q ^ μ.card * ρ ^ (2 * μ.card) = r ^ (4 * μ.card) by
      rw [show q = r ^ 4 / ρ ^ 2 by dsimp [q]; ring, div_pow, ← pow_mul, ← pow_mul]
      field_simp [pow_ne_zero _ hρ0.ne']] at hmul
  have hS : (∑ κ ∈ μ.subdiagrams, r ^ (2 * μ.card) * ‖skewSchurSpec κ μ s'‖ ^ 2) ≤
      r ^ (4 * μ.card) * ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t'‖ ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun κ _ ↦ ?_
    rw [show r ^ (4 * μ.card) * ‖skewSchurSpec κ μ t'‖ ^ 2 =
        r ^ (2 * μ.card) * (r ^ (2 * κ.card) * ‖skewSchurSpec κ μ s'‖ ^ 2) by
      dsimp only [s']; rw [← norm_skewSchurSpec_scale_sq hr0]; ring]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr1))
      (by positivity)
  rw [show (∑' lam, ‖skewSchurSpec μ lam t'‖ ^ 2 * r ^ (2 * lam.card)) = r ^ (2 * μ.card) *
    ∑' lam, ‖skewSchurSpec μ lam s'‖ ^ 2 by dsimp [s']; simp_rw [norm_skewSchurSpec_scale_sq hr0,
      tsum_mul_left]]
  refine (mul_le_mul_of_nonneg_left hZ (by positivity)).trans ?_; rw [mul_left_comm, mul_sum]
  exact (mul_le_mul_of_nonneg_left hS (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hD (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

/-- Uniform exponential bound $\sum_{\lambda \in \mathbb{Y}} \|s_{\lambda \setminus \mu}(t')\|
(\rho')^{|\lambda|} \le C \rho^{|\mu|}$ for $1 \le \rho' < \min(\sqrt{\rho}, R)$. -/
theorem exists_tsum_norm_skewSchurSpec_mul_pow_le {t' : ParamSeq} {R ρ ρ' : ℝ}
    (ht' : HasAnalyticRadius t' R) (hρ1 : 1 < ρ) (hρ'1 : 1 ≤ ρ')
    (hρ'lt : ρ' < min (Real.sqrt ρ) R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : YoungDiagram,
      (∑' lam : YoungDiagram, ‖skewSchurSpec μ lam t'‖ * ρ' ^ lam.card) ≤ C * ρ ^ μ.card := by
  obtain ⟨r, hρ'r, hrmin⟩ := exists_between hρ'lt
  have hrR : r < R := lt_of_lt_of_le hrmin (min_le_right _ _)
  have ⟨hr0, hρ0⟩ : 0 < r ∧ 0 < ρ := ⟨by linarith, by linarith⟩
  have hr2 : r ^ 2 < ρ := by
    have := mul_self_lt_mul_self hr0.le (lt_of_lt_of_le hrmin (min_le_left _ _))
    rwa [Real.mul_self_sqrt hρ0.le, ← sq] at this
  obtain ⟨M, hM0, hM⟩ := tsum_norm_skewSchurSpec_sq_scale_le ht' hρ1 (hρ'1.trans hρ'r.le) hr2 hrR
  let q := (ρ' / r) ^ 2; have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hr0).mpr hρ'r) two_ne_zero
  have hgeom := summable_pow_card_youngDiagram hq0 hq1
  refine ⟨(M + ∑' lam : YoungDiagram, q ^ lam.card) / 2, by
    have : 0 ≤ ∑' lam : YoungDiagram, q ^ lam.card := tsum_nonneg fun _ ↦ pow_nonneg hq0 _
    linarith, fun μ ↦ ?_⟩
  let f lam := ‖skewSchurSpec μ lam t'‖
  have hs1 := summable_norm_skewSchurSpec_mul_pow ht' hρ'1
    (lt_of_lt_of_le hρ'lt (min_le_right _ _)) μ
  have hs2 : Summable fun lam : YoungDiagram ↦ f lam ^ 2 * r ^ (2 * lam.card) :=
    ((summable_norm_skewSchurSpec_sq (hasAnalyticRadius_scaleParam ht' hr0 hrR) μ).mul_left
      (r ^ (2 * μ.card))).congr fun _ ↦ (norm_skewSchurSpec_scale_sq hr0).symm
  have hterm lam : 2 * (f lam * ρ' ^ lam.card / ρ ^ μ.card) ≤
      (f lam ^ 2 * r ^ (2 * lam.card)) / ρ ^ (2 * μ.card) + q ^ lam.card := by
    have h2 := two_mul_le_add_sq (f lam * r ^ lam.card / ρ ^ μ.card) ((ρ' / r) ^ lam.card)
    rw [show (f lam * r ^ lam.card / ρ ^ μ.card) ^ 2 = f lam ^ 2 * r ^ (2 * lam.card) /
        ρ ^ (2 * μ.card) by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm lam.card,
          mul_comm μ.card], show ((ρ' / r) ^ lam.card) ^ 2 = q ^ lam.card by
        dsimp [q]; rw [← pow_mul, ← pow_mul, mul_comm]] at h2
    exact (le_of_eq (by rw [div_pow]; field_simp [pow_ne_zero _ hr0.ne'])).trans h2
  have hsum := ((hs1.div_const (ρ ^ μ.card)).mul_left 2).tsum_le_tsum hterm
    ((hs2.div_const (ρ ^ (2 * μ.card))).add hgeom)
  rw [tsum_mul_left, tsum_div_const, (hs2.div_const _).tsum_add hgeom, tsum_div_const] at hsum
  have := (div_le_iff₀ (pow_pos hρ0 _)).mpr (hM μ)
  exact (div_le_iff₀ (pow_pos hρ0 _)).mp (by linarith)

/-- Absolute summability of `u S • gammaMinusBasis t' S`. -/
theorem summable_norm_smul_gammaMinusBasis {t' : ParamSeq} {R ρ : ℝ}
    (ht' : HasAnalyticRadius t' R) {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) :
    Summable fun S : MayaState ↦ ‖u S • gammaMinusBasis t' S‖ := by
  obtain ⟨M, hM0, hM⟩ := tsum_norm_skewSchurSpec_sq_scale_le ht' hu.1 le_rfl (by simpa using hu.1)
    ht'.1
  refine (hu.2.mul_left (Real.sqrt M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun S ↦ ?_
  obtain ⟨c, μ, rfl⟩ := eqMaya S; rw [norm_smul]
  have hnorm_sq : ‖gammaMinusBasis t' (mayaOfShiftedYoung c μ)‖ ^ 2 =
      ∑' lam : YoungDiagram, ‖skewSchurSpec μ lam t'‖ ^ 2 := by
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (gammaMinusBasis t' (mayaOfShiftedYoung c μ))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    rw [h2, ← mayaStateEquivIntProdYoung.symm.tsum_eq, ← tsum_fst c]
    exact tsum_congr fun p ↦ by rw [eSymm, gmE ht']; split_ifs <;> simp
  have hnorm_le : ‖gammaMinusBasis t' (mayaOfShiftedYoung c μ)‖ ≤ Real.sqrt M * ρ ^ μ.card := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg M)
      (pow_nonneg (by linarith [hu.1]) _)), hnorm_sq]
    exact Real.sqrt_le_sqrt (by
      rw [mul_pow, Real.sq_sqrt hM0, ← pow_mul, mul_comm μ.card 2]; simpa using hM μ)
  have hpow_le : ρ ^ μ.card ≤ ρ ^ mayaEnergy (mayaOfShiftedYoung c μ) := by
    rw [meM, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu.1.le (by linarith [sq_nonneg (c : ℝ)])
  exact (mul_le_mul_of_nonneg_left (hnorm_le.trans (mul_le_mul_of_nonneg_left hpow_le
    (Real.sqrt_nonneg M))) (norm_nonneg _)).trans_eq (by ring)

private lemma summ_gm {t' : ParamSeq} {R ρ : ℝ} (ht' : HasAnalyticRadius t' R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) :
    Summable fun S : MayaState ↦ u S • gammaMinusBasis t' S :=
  .of_norm (summable_norm_smul_gammaMinusBasis ht' hu)
private lemma tsum_mul_gm_eval {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R)
    (v : MayaState → ℂ) (c : ℤ) (lam : YoungDiagram) :
    (∑' S : MayaState, v S * gammaMinusBasis t S (mayaOfShiftedYoung c lam)) =
      ∑ ν ∈ lam.subdiagrams, v (mayaOfShiftedYoung c ν) * skewSchurSpec ν lam t := by
  rw [tsum_eq_sum (s := lam.subdiagrams.image (mayaOfShiftedYoung c)) (fun S hS ↦ by
      obtain ⟨c', ν, rfl⟩ := eqMaya S; rw [gmE ht]
      by_cases hc : c' = c; · subst hc; simp [skewNMem fun hm ↦ hS (mem_image_of_mem _ hm)]
      · simp [hc]), sum_image fun _ _ _ _ h ↦ (mayaOfShiftedYoung_inj.mp h).2]
  exact sum_congr rfl fun _ _ ↦ by rw [gmE ht, ite_eq_left rfl]

/-- Analytic negative vertex operator $\Gamma_-(t') u = \sum_S u(S) \Gamma_-(t') v_S$ on
`WedgeHilbert` (convergent under `HasAnalyticRadius t' R` and `HasExpEnergyDecay u ρ`, defaulting
to `0` if the `tsum` fails to converge). -/
noncomputable def gammaMinusVec (t' : ParamSeq) (u : WedgeHilbert) : WedgeHilbert :=
  ∑' S : MayaState, u S • gammaMinusBasis t' S
lemma gammaMinusVec_def (t' : ParamSeq) (u : WedgeHilbert) :
    gammaMinusVec t' u = ∑' S : MayaState, u S • gammaMinusBasis t' S := by rfl
/-- Evaluation of `gammaMinusVec t'` on a basis vector `wedgeBasis S`. -/
@[simp, grind =] theorem gammaMinusVec_wedgeBasis (t' : ParamSeq) (S : MayaState) :
    gammaMinusVec t' (wedgeBasis S) = gammaMinusBasis t' S := by
  rw [gammaMinusVec_def, tsum_eq_single S]; · simp
  · exact fun _ hS' ↦ by simp [wedgeBasis_apply, hS']

/-- At $t' = 0$, `gammaMinusVec 0` acts as the identity on `WedgeHilbert`. -/
@[simp, grind =] theorem gammaMinusVec_zero (u : WedgeHilbert) : gammaMinusVec 0 u = u := by
  rw [gammaMinusVec_def]; simp_rw [gammaMinusBasis_zero]
  exact ((wedgeHilbertBasis.hasSum_repr u).congr_fun fun S ↦ by
    simp [HilbertBasis.repr_apply_apply, inner_wedgeBasis_left]).tsum_eq

/-- Compatibility of `gammaMinusVec` with `gammaMinusFock` on `fockToHilbert x`. -/
theorem gammaMinusVec_fockToHilbert (t' : ParamSeq) (x : FermionFock ℂ) :
    gammaMinusVec t' (fockToHilbert x) = gammaMinusFock t' x := by
  rw [gammaMinusVec_def, gammaMinusFock_def, Finsupp.linearCombination_apply, Finsupp.sum,
    tsum_eq_sum (s := x.support)]
  · exact sum_congr rfl fun _ _ ↦ by rw [fockToHilbert_apply_eval]
  · exact fun _ hS ↦ by rw [fockToHilbert_apply_eval, Finsupp.notMem_support_iff.mp hS, zero_smul]

/-- Action of `gammaMinusVec t'` on `vacuumVec n` yields `gammaMinusVac t' n`. -/
@[simp, grind =] theorem gammaMinusVec_vacuumVec (t' : ParamSeq) (n : ℤ) :
    gammaMinusVec t' (vacuumVec n) = gammaMinusVac t' n := by
  rw [vacuumVec_def, gammaMinusVec_wedgeBasis, gammaMinusVac_def]

/-- Coordinate evaluation of $\Gamma_-(t') u$ at $\mathfrak{S}_c(\lambda)$ as a finite sum over
$\mu \subseteq \lambda$. -/
theorem gammaMinusVec_eval_mayaOfShiftedYoung {t' : ParamSeq} {R ρ : ℝ}
    (ht' : HasAnalyticRadius t' R) {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ)
    (c : ℤ) (lam : YoungDiagram) : gammaMinusVec t' u (mayaOfShiftedYoung c lam) =
      ∑ μ ∈ lam.subdiagrams, u (mayaOfShiftedYoung c μ) * skewSchurSpec μ lam t' := by
  rw [gammaMinusVec_def, tsum_smul_eval (summ_gm ht' hu), tsum_mul_gm_eval ht']

/-- Exponential energy decay preservation for `gammaMinusVec t' u`. -/
theorem hasExpEnergyDecay_gammaMinusVec {t' : ParamSeq} {R ρ ρ' : ℝ}
    (ht' : HasAnalyticRadius t' R) {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ)
    (hρ'1 : 1 < ρ') (hρ'lt : ρ' < min (Real.sqrt ρ) R) :
    HasExpEnergyDecay (gammaMinusVec t' u) ρ' := by
  refine ⟨hρ'1, mayaStateEquivIntProdYoung.symm.summable_iff.mp ?_⟩
  obtain ⟨C, _, hC⟩ := exists_tsum_norm_skewSchurSpec_mul_pow_le ht' hu.1 hρ'1.le hρ'lt
  let M := mayaOfShiftedYoung
  let F : (ℤ × YoungDiagram) × YoungDiagram → ℝ := fun ⟨⟨c, μ⟩, lam⟩ ↦
    ‖u (M c μ)‖ * ‖skewSchurSpec μ lam t'‖ * ρ' ^ mayaEnergy (M c lam)
  have hF0 q : 0 ≤ F q :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg (by linarith) _)
  have hF_eq c μ lam : F ((c, μ), lam) =
      (‖u (M c μ)‖ * ρ' ^ ((c : ℝ) ^ 2 / 2)) * (‖skewSchurSpec μ lam t'‖ * ρ' ^ lam.card) := by
    dsimp [F]; rw [meM, add_comm, Real.rpow_add (by linarith), Real.rpow_natCast]; ring
  have hF_row (p : ℤ × YoungDiagram) : Summable fun lam ↦ F (p, lam) :=
    ((summable_norm_skewSchurSpec_mul_pow ht' hρ'1.le (lt_of_lt_of_le hρ'lt (min_le_right _ _))
      p.2).mul_left _).congr fun lam ↦ (hF_eq p.1 p.2 lam).symm
  have hu_p : Summable fun p : ℤ × YoungDiagram ↦ ‖u (M p.1 p.2)‖ * ρ ^ mayaEnergy (M p.1 p.2) :=
    (mayaStateEquivIntProdYoung.symm.summable_iff.mpr hu.2).congr fun _ ↦ by simp [M]
  have hρ'ρ : ρ' ≤ ρ := (lt_of_lt_of_le hρ'lt (min_le_left _ _)).le.trans
    ((Real.sqrt_le_left (by linarith [hu.1])).mpr (by nlinarith [hu.1]))
  have hF_col : Summable fun p : ℤ × YoungDiagram ↦ ∑' lam : YoungDiagram, F (p, lam) := by
    refine (hu_p.mul_left C).of_nonneg_of_le (fun p ↦ tsum_nonneg fun lam ↦ hF0 (p, lam))
      fun ⟨c, μ⟩ ↦ ?_; simp_rw [hF_eq, tsum_mul_left]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hρ'ρ
        (by positivity)) (norm_nonneg _)) (hC μ) (tsum_nonneg fun _ ↦ by positivity)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith [hu.1]) _))).trans_eq ?_
    rw [meM, add_comm, Real.rpow_add (by linarith [hu.1]), Real.rpow_natCast]; ring
  let sw : (ℤ × YoungDiagram) × YoungDiagram ≃ (ℤ × YoungDiagram) × YoungDiagram :=
    ⟨fun ⟨⟨c, l⟩, μ⟩ ↦ ⟨⟨c, μ⟩, l⟩, fun ⟨⟨c, μ⟩, l⟩ ↦ ⟨⟨c, l⟩, μ⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have hFs := (summable_prod_of_nonneg fun q ↦ hF0 (sw q)).mp
    (sw.summable_iff.mpr ((summable_prod_of_nonneg hF0).mpr ⟨hF_row, hF_col⟩))
  refine hFs.2.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (by linarith) _)) fun ⟨c, lam⟩ ↦ ?_
  simp only [Function.comp_apply, eSymm, gammaMinusVec_eval_mayaOfShiftedYoung ht' hu]
  refine ((mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ ↦
    norm_mul _ _)) (Real.rpow_nonneg (by linarith) _)).trans_eq (sum_mul _ _ _)).trans ?_
  exact (hFs.1 (c, lam)).sum_le_tsum _ fun μ _ ↦ hF0 (sw ((c, lam), μ))

/-- Cocycle semigroup identity for skew-Schur specializations:
$s_{\lambda \setminus \mu}(t_1 + t_2) =
\sum_{\nu \subseteq \lambda} s_{\nu \setminus \mu}(t_1) s_{\lambda \setminus \nu}(t_2)$. -/
theorem skewSchurSpec_add (μ lam : YoungDiagram) (t₁ t₂ : ParamSeq) :
    skewSchurSpec μ lam (t₁ + t₂) =
      ∑ ν ∈ lam.subdiagrams, skewSchurSpec μ ν t₁ * skewSchurSpec ν lam t₂ := by
  have h := congrArg (fun f : FermionFock ℂ ↦ f (mayaOfShiftedYoung 0 μ))
    (congrArg (fun T ↦ T (fermBasis ℂ (mayaOfShiftedYoung 0 lam))) (gammaPlusEnd_add t₁ t₂))
  rw [gammaPlusEnd_mayaOfShiftedYoung, eval_sum_fb, mul_apply_eq_comp,
    gammaPlusEnd_mayaOfShiftedYoung, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h
  simp_rw [map_smul, gammaPlusEnd_mayaOfShiftedYoung, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, eval_sum_fb] at h
  rw [show (if True ∧ μ ∈ lam.subdiagrams then skewSchurSpec μ lam (t₁ + t₂) else 0) =
      skewSchurSpec μ lam (t₁ + t₂) by
    by_cases hμl : μ ∈ lam.subdiagrams; · exact ite_eq_left ⟨trivial, hμl⟩
    · rw [ite_eq_right fun h' ↦ hμl h'.2, skewNMem hμl]] at h
  refine h.trans (sum_congr rfl fun ν _ ↦ ?_)
  by_cases hμν : μ ∈ ν.subdiagrams; · rw [ite_eq_left ⟨trivial, hμν⟩, mul_comm]
  · rw [ite_eq_right fun h' ↦ hμν h'.2, mul_zero, skewNMem hμν, zero_mul]

private lemma hasAnalyticRadius_add_min {t₁ t₂ : ParamSeq} {R₁ R₂ : ℝ}
    (ht₁ : HasAnalyticRadius t₁ R₁) (ht₂ : HasAnalyticRadius t₂ R₂) :
    HasAnalyticRadius (t₁ + t₂) (min R₁ R₂) :=
  hasAnalyticRadius_add (hasAnalyticRadius_mono ht₁ (lt_min ht₁.1 ht₂.1) (min_le_left _ _))
    (hasAnalyticRadius_mono ht₂ (lt_min ht₁.1 ht₂.1) (min_le_right _ _))

/-- Semigroup `HasSum` expansion of $\Gamma_-(t_1 + t_2) v_S$ as
$\sum_{S'} (\Gamma_-(t_2) v_S)(S') \Gamma_-(t_1) v_{S'}$. -/
theorem hasSum_gammaMinusBasis_add {t₁ t₂ : ParamSeq} {R₁ R₂ : ℝ}
    (ht₁ : HasAnalyticRadius t₁ R₁) (ht₂ : HasAnalyticRadius t₂ R₂) (S : MayaState) :
    HasSum (fun S' : MayaState ↦ gammaMinusBasis t₂ S S' • gammaMinusBasis t₁ S')
      (gammaMinusBasis (t₁ + t₂) S) := by
  obtain ⟨ρ₀, hρ₀1, hρ₀R₂⟩ := exists_between ht₂.1
  have hsumm := summ_gm ht₁ (hasExpEnergyDecay_gammaMinusBasis ht₂ hρ₀1 hρ₀R₂ S)
  suffices h : (∑' S', gammaMinusBasis t₂ S S' • gammaMinusBasis t₁ S') =
      gammaMinusBasis (t₁ + t₂) S from h ▸ hsumm.hasSum
  obtain ⟨c, μ, rfl⟩ := eqMaya S; ext T; obtain ⟨c', lam, rfl⟩ := eqMaya T
  rw [gmE (hasAnalyticRadius_add_min ht₁ ht₂), tsum_smul_eval hsumm]
  by_cases hcc : c = c'
  · subst hcc; rw [ite_eq_left rfl, add_comm t₁ t₂, skewSchurSpec_add, tsum_mul_gm_eval ht₁]
    exact sum_congr rfl fun ν _ ↦ by rw [gmE ht₂, ite_eq_left rfl, mul_comm]
  · rw [ite_eq_right hcc]; refine (tsum_congr fun S' ↦ ?_).trans tsum_zero
    obtain ⟨a, ν, rfl⟩ := eqMaya S'; rw [gmE ht₂, gmE ht₁]
    by_cases h1 : c = a; · subst h1; simp [hcc]
    · simp [h1]

/-- Semigroup law $\Gamma_-(t_1) (\Gamma_-(t_2) u) = \Gamma_-(t_1 + t_2) u$. -/
theorem gammaMinusVec_add {t₁ t₂ : ParamSeq} {R₁ R₂ ρ : ℝ}
    (ht₁ : HasAnalyticRadius t₁ R₁) (ht₂ : HasAnalyticRadius t₂ R₂)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) :
    gammaMinusVec t₁ (gammaMinusVec t₂ u) = gammaMinusVec (t₁ + t₂) u := by
  obtain ⟨ρ', hρ'1, hρ'lt⟩ := exists_between (lt_min ((Real.lt_sqrt (by norm_num)).mpr
    (by simpa using hu.1)) ht₂.1)
  have hu2 := hasExpEnergyDecay_gammaMinusVec ht₂ hu hρ'1 hρ'lt
  ext T; obtain ⟨c, lam, rfl⟩ := eqMaya T
  rw [gammaMinusVec_def t₁, tsum_smul_eval (summ_gm ht₁ hu2), tsum_mul_gm_eval ht₁,
    gammaMinusVec_eval_mayaOfShiftedYoung (hasAnalyticRadius_add_min ht₁ ht₂) hu]
  simp_rw [gammaMinusVec_eval_mayaOfShiftedYoung ht₂ hu, sum_mul]
  have hsub : (∑ ν ∈ lam.subdiagrams, ∑ μ ∈ ν.subdiagrams,
      u (mayaOfShiftedYoung c μ) * skewSchurSpec μ ν t₂ * skewSchurSpec ν lam t₁) =
      ∑ ν ∈ lam.subdiagrams, ∑ μ ∈ lam.subdiagrams,
        u (mayaOfShiftedYoung c μ) * skewSchurSpec μ ν t₂ * skewSchurSpec ν lam t₁ :=
    sum_congr rfl fun ν hν ↦ sum_subset (fun μ hμ ↦ YoungDiagram.mem_subdiagrams.mpr
      ((YoungDiagram.mem_subdiagrams.mp hμ).trans (YoungDiagram.mem_subdiagrams.mp hν)))
      fun μ _ hμ ↦ by rw [skewNMem hμ, mul_zero, zero_mul]
  rw [hsub, sum_comm]; refine sum_congr rfl fun μ _ ↦ ?_
  rw [add_comm t₁ t₂, skewSchurSpec_add, mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Pairing transpose between `gammaMinusVec t'` and `gammaPlusEnd t'`. -/
theorem fockPairing_gammaMinusVec_gammaPlusEnd {t' : ParamSeq} {R ρ : ℝ}
    (ht' : HasAnalyticRadius t' R) {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ)
    (x : FermionFock ℂ) : fockPairing (gammaMinusVec t' u) (fockToHilbert x) =
      fockPairing u (fockToHilbert (gammaPlusEnd t' x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [fockPairing_def]
  | add _ _ hx₁ hx₂ => simp only [map_add, fp_add_r, hx₁, hx₂]
  | single S a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      fp_smul_r, fp_smul_r]; refine congrArg (a * ·) ?_
    obtain ⟨c, lam, rfl⟩ := eqMaya S
    rw [← fermBasis_def, fockToHilbert_fermBasis, fockPairing_wedgeBasis_right,
      gammaMinusVec_eval_mayaOfShiftedYoung ht' hu, gammaPlusEnd_mayaOfShiftedYoung, map_sum,
      fp_sum_r]
    exact sum_congr rfl fun μ _ ↦ by
      rw [map_smul, fp_smul_r, fockToHilbert_fermBasis, fockPairing_wedgeBasis_right, mul_comm]

/-- Coordinate of $\Gamma_+(t) u$ at basis state `S`, defined by transpose
$\langle\!\langle \Gamma_-(t) v_S, u \rangle\!\rangle$. -/
noncomputable def gammaPlusCoord (t : ParamSeq) (u : WedgeHilbert) (S : MayaState) : ℂ :=
  fockPairing (gammaMinusBasis t S) u
lemma gammaPlusCoord_def (t : ParamSeq) (u : WedgeHilbert) (S : MayaState) :
    gammaPlusCoord t u S = fockPairing (gammaMinusBasis t S) u := by rfl
/-- Compatibility of `gammaPlusCoord t` with `gammaPlusEnd t` on finite Fock vectors. -/
theorem gammaPlusCoord_fockToHilbert {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R)
    (x : FermionFock ℂ) (S : MayaState) :
    gammaPlusCoord t (fockToHilbert x) S = gammaPlusEnd t x S := by
  rw [gammaPlusCoord_def, ← gammaMinusVec_wedgeBasis t S, fockPairing_gammaMinusVec_gammaPlusEnd ht
      (hasExpEnergyDecay_wedgeBasis (by norm_num : (1 : ℝ) < 2) S),
    fockPairing_wedgeBasis_left, fockToHilbert_apply_eval]

/-- Hilbert-space vertex commutation $(\Gamma_+(t) \Gamma_-(t') x)(S) =
Z_{t,t'} (\Gamma_-(t') \Gamma_+(t) x)(S)$. -/
theorem gammaPlusCoord_gammaMinusFock {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (x : FermionFock ℂ) (S : MayaState) :
    gammaPlusCoord t (gammaMinusFock t' x) S =
      zPartFn t t' * gammaMinusFock t' (gammaPlusEnd t x) S := by
  obtain ⟨c, μ, rfl⟩ := eqMaya S; rw [gammaPlusCoord_def]
  induction x using Finsupp.induction_linear with
  | zero => simp [fockPairing_def]
  | add _ _ hx₁ hx₂ =>
    simp only [map_add, fp_add_r, lp.coeFn_add, Pi.add_apply, hx₁, hx₂, mul_add]
  | single S' a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      fp_smul_r, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    refine congrArg (a * ·) ?_; obtain ⟨c', ν, rfl⟩ := eqMaya S'
    rw [← fermBasis_def, gammaMinusFock_fermBasis, fockPairing_gammaMinusBasis ht' ht c c' μ ν,
      zPartFn_comm, gammaPlusEnd_mayaOfShiftedYoung, map_sum, lp.coeFn_sum, Finset.sum_apply,
      mul_sum]
    by_cases hcc : c = c'
    · subst hcc; rw [ite_eq_left rfl]
      have hs κ (_ : κ ∈ ν.subdiagrams) : gammaMinusFock t' (skewSchurSpec κ ν t •
          fermBasis ℂ (mayaOfShiftedYoung c κ)) (mayaOfShiftedYoung c μ) =
          if κ ∈ μ.subdiagrams then skewSchurSpec κ ν t * skewSchurSpec κ μ t' else 0 := by
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, gammaMinusFock_fermBasis, gmE ht',
          ite_eq_left rfl]
        split_ifs with hκμ <;> [rfl; rw [skewNMem hκμ, mul_zero]]
      rw [sum_congr rfl hs, ← sum_filter, filter_mem_eq_inter, inter_comm, mul_sum]
    · rw [ite_eq_right hcc, sum_eq_zero fun _ _ ↦ by
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, gammaMinusFock_fermBasis,
          gmE ht', ite_eq_right (Ne.symm hcc), mul_zero], mul_zero]

/-- Charged-vacuum vertex commutation $\langle\!\langle \Gamma_-(t) v_n, \Gamma_-(t') u
\rangle\!\rangle = Z_{t,t'} \langle\!\langle \Gamma_-(t) v_n, u \rangle\!\rangle$. -/
theorem fockPairing_gammaMinusVac_gammaPlus {t t' : ParamSeq} {R₁ R₂ ρ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (n : ℤ) :
    fockPairing (gammaMinusVac t n) (gammaMinusVec t' u) =
      zPartFn t t' * fockPairing (gammaMinusVac t n) u := by
  let L : WedgeHilbert →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun v ↦ fockPairing (gammaMinusVac t n) v
      map_add' := fp_add_r _, map_smul' := fun m x ↦ fp_smul_r m _ x }
    ‖gammaMinusVac t n‖ (norm_fockPairing_le _)
  have h2 (S : MayaState) : fockPairing (gammaMinusVac t n) (gammaMinusBasis t' S) =
      zPartFn t t' * gammaMinusVac t n S := by
    obtain ⟨c, μ, rfl⟩ := eqMaya S; conv_lhs => rw [gammaMinusVac_def, ← mayaOfShiftedYoung_bot]
    rw [fockPairing_gammaMinusBasis ht' ht n c ⊥ μ, gammaMinusVac_apply ht]
    by_cases hcn : c = n; · subst hcn; simp [zPartFn_comm]
    · simp [hcn, Ne.symm hcn]
  rw [gammaMinusVec_def, show fockPairing (gammaMinusVac t n) (∑' S, u S • gammaMinusBasis t' S) =
      L (∑' S, u S • gammaMinusBasis t' S) from rfl, ← ((summ_gm ht' hu).hasSum.mapL L).tsum_eq,
    tsum_congr (g := fun S ↦ zPartFn t t' * (gammaMinusVac t n S * u S)) fun S ↦ by
      change fockPairing _ (u S • _) = _; rw [fp_smul_r, h2 S]; ring,
    tsum_mul_left, ← fockPairing_def]

/-- Vertex-dressed matrix-element function $\tilde{\tau}_n(t, t'; A) :=
\langle\!\langle A \Gamma_-(t') v_n, \Gamma_-(t) v_n \rangle\!\rangle$. -/
noncomputable def tildeTauFn (n : ℤ) (t t' : ParamSeq) (A : WedgeHilbert →L[ℂ] WedgeHilbert) : ℂ :=
  fockPairing (A (gammaMinusVac t' n)) (gammaMinusVac t n)
lemma tildeTauFn_def (n : ℤ) (t t' : ParamSeq) (A : WedgeHilbert →L[ℂ] WedgeHilbert) :
    tildeTauFn n t t' A = fockPairing (A (gammaMinusVac t' n)) (gammaMinusVac t n) := by rfl

/-- Normalization of $\tilde{\tau}_n$ at the identity operator: $\tilde{\tau}_n(t, t'; 1) =
Z_{t,t'}$. -/
theorem tildeTauFn_one {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁)
    (ht' : HasAnalyticRadius t' R₂) (n : ℤ) : tildeTauFn n t t' 1 = zPartFn t t' := by
  rw [tildeTauFn_def, one_apply_eq_self, fockPairing_gammaMinusVac ht ht', ite_eq_left rfl]

end Papers.arxiv_2403_18141
