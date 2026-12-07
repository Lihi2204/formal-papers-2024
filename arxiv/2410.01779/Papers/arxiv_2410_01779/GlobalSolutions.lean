module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v4),
   https://arxiv.org/abs/2410.01779v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_01779.LossDecoupling
public import Papers.arxiv_2410_01779.PartialSolutions

/-!
# Composed Global Solutions, Perfect Memorization, and Mixed Order-4/6 Minimizers

This module formalizes the composed global and partial solutions for modular addition on
$\mathbb{Z}_d$ from Section 5 and Appendix D.2 of `arXiv:2410.01779v4` under standard Lean axioms,
connecting `PartialSolutions` to the spectral loss in `WeightSemiring` and spatial loss in
`LossDecoupling`:

1. **Character basis and real cube-root scales**: canonical isomorphism `ZMod.stdAddCharEquiv` on
   `ZMod d` (from `PaperLib.Analysis.Fourier.CyclicPlancherel`) and real inverse cube roots
   `realInvCubeRoot` ($x^{-1/3}$).
2. **Half-frequency set and Nyquist frequency**: `halfFreqs d`, odd-$d$ dichotomy, and even-$d$
   trichotomy with `nyquistFreq d` ($d/2$).
3. **Order-$6$ global solutions**: `solF6` and `solF6Real` achieving order $3(d-1)$ and
   `spatialLoss = 0` for odd $d$, plus even-$d$ Nyquist solution `solF6Even` of order $3d - 4$.
4. **Order-$d^2$ perfect memorization**: `solZAlpha`, `solZBeta`, `solPerfectMem`,
   `solPerfectMemReal` (`spatialLoss = 0`), and spatial delta weights
   `rawPerfectMem_spatialWeights`.
5. **Order-$4$ partial and mixed order-$4/6$ global solutions**: `solF4` on
   $R_{\mathrm{c}} \cup R_*$ and `solF46` / `solF46Real` of order $2d < 3(d-1)$ ($d \ge 5$)
   achieving `spatialLoss = 0` via cross-frequency cancellation without satisfying
   `SatisfiesSufficientGlobalCond`, together with a counterexample showing literal Corollary 1 fails
   without the sufficient global condition (`cor1_non_sufficient_mul_unit_counterexample`).

## Main declarations

* `Papers.arxiv_2410_01779.realInvCubeRoot`, `Papers.arxiv_2410_01779.halfFreqs`,
  `Papers.arxiv_2410_01779.nyquistFreq`.
* `Papers.arxiv_2410_01779.solF6`, `Papers.arxiv_2410_01779.solF6Real`,
  `Papers.arxiv_2410_01779.solF6Real_spatialLoss_eq_zero`, `Papers.arxiv_2410_01779.solF6Even`,
  `Papers.arxiv_2410_01779.solF6Even_spatialLoss_eq_zero`.
* `Papers.arxiv_2410_01779.solZAlpha`, `Papers.arxiv_2410_01779.solZBeta`,
  `Papers.arxiv_2410_01779.solPerfectMem`, `Papers.arxiv_2410_01779.solPerfectMemReal`,
  `Papers.arxiv_2410_01779.solPerfectMemReal_spatialLoss_eq_zero`,
  `Papers.arxiv_2410_01779.rawPerfectMem_spatialWeights`.
* `Papers.arxiv_2410_01779.solF4`, `Papers.arxiv_2410_01779.solF6Perturbed`,
  `Papers.arxiv_2410_01779.solF46`, `Papers.arxiv_2410_01779.solF46Real`,
  `Papers.arxiv_2410_01779.solF46Real_spatialLoss_eq_zero`,
  `Papers.arxiv_2410_01779.cor1_non_sufficient_mul_unit_counterexample`.

## Source correspondence

* Section 4, Corollary 1 (`co:algebraoptimizer`): `cor1_non_sufficient_mul_unit_counterexample`.
* Section 5, Corollary 2 (`co:order-6`), Even-$d$ Remark, Appendix D.2: `halfFreqs`,
  `nyquistFreq`, `solF6`, `solF6Real`, `solF6Real_spatialLoss_eq_zero`, `solZUOne_selfConj_props`,
  `solF6Even`, `solF6Even_spatialLoss_eq_zero`.
* Section 5, Corollary 3 (`co:perfectmem`), Appendix D.2: `genUAlpha`, `genUBeta`,
  `solZAlpha`, `solZBeta`, `evalSP_solZAlpha_eq_sum_pow`, `evalSP_solZBeta_eq_sum_pow`,
  `solPerfectMem`, `solPerfectMemReal_spatialLoss_eq_zero`, `rawPerfectMem_spatialWeights`.
* Section 5, Corollary 4 (`co:order-4`), Appendix D.2: `genUXi`, `solZXi`, `solF4`, `solF4_ord`,
  `solF4_hasZeroSet_rc_rstar`, `solF4_spCross_self`, `solF4_spSelf_rn_ne_zero`.
* Section 5, Corollary 5 (`co:foursixsol`), Fig. 5, Appendix D.2:
  `spectralLoss_eq_zero_of_sum_rn_zero`, `solF6PerturbedWith`, `solF6Perturbed`, `solF46`,
  `solF46_ord`, `solF46_sum_rn_eq_zero`, `solF46_not_satisfiesSufficientGlobalCond`,
  `solF46_spectralLoss_eq_zero`, `solF46Real`, `solF46Real_spatialLoss_eq_zero`.

## Formalization Notes

* Section 4, Corollary 1 (`co:algebraoptimizer`, `neurips2025.tex:341-344` in `arXiv:2410.01779v4`):
  claims $\mathbf{z} * \mathbf{y}$ is a global solution whenever $\mathbf{z}$ is a global
  solution and $\mathbf{y}$ is a unit weight. For the non-sufficient zero-loss solution
  $\mathbf{z} = \mathbf{z}_{F4/6}$ on $\mathbb{Z}_5$ (`solF46Real`), multiplying by the unit
  weight $\mathbf{1}_1 + \mathbf{u}^{(2)}_{[2,2,1/4]}$ destroys cross-frequency $R_{\mathrm{n}}$
  cancellation and produces strictly positive loss
  (`cor1_non_sufficient_mul_unit_counterexample`). The sharp repair requires
  `SatisfiesSufficientGlobalCond z` (`satisfiesSufficientGlobalCond_mul_unit` in
  `WeightSemiring.lean`).
* Appendix D.2 (`proofs2.tex:289` in `arXiv:2410.01779v4`): the bank-$c$ bias
  $[\hat{\mathbf{z}}^{(k_0)}_{F6}]_{cmj} = -\frac{1}{3}(1 + i)$ is derived from the unscaled
  $R_{\mathrm{n}}$ sums (`solF6PerturbedWith_unscaled_sum_rn_eq_zero`), omitting the cubic scales
  $(6^{-1/3})^3 = 1/6$ and $(4^{-1/3})^3 = 1/4$ in `co:foursixsol` (`neurips2025.tex:503`). With
  those scales, cancellation requires $\gamma = -\frac{1}{2}(1 + i)$ (`solF6Perturbed`,
  `solF46_sum_rn_eq_zero`); plugging $-\frac{1}{3}(1 + i)$ into `co:foursixsol` on $\mathbb{Z}_5$
  ($k_0 = 1$, $\xi = 1$) leaves $\sum_{k'} r_{a, k', -k', 2} = \frac{1 + i}{3} \neq 0$ and strictly
  positive spectral loss (`solF46_unscaled_bias_counterexample`).
-/

public section
namespace Papers.arxiv_2410_01779
open scoped BigOperators

/-! ### Real Cube-Root Scales on $\mathbb{Z}_d$ -/

/-- Real inverse cube-root scalar $x^{-1/3} \in \mathbb{R}$ embedded into $\mathbb{C}$. -/
noncomputable def realInvCubeRoot (x : ℝ) : ℂ := (((x⁻¹) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
theorem realInvCubeRoot_def (x : ℝ) :
    realInvCubeRoot x = (((x⁻¹) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by rfl
theorem star_realInvCubeRoot (x : ℝ) : star (realInvCubeRoot x) = realInvCubeRoot x := by
  rw [realInvCubeRoot_def, Complex.star_def, Complex.conj_ofReal]
theorem realInvCubeRoot_cubed {x : ℝ} (hx : 0 < x) : (realInvCubeRoot x) ^ 3 = (x : ℂ)⁻¹ := by
  rw [realInvCubeRoot_def, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (inv_nonneg.mpr hx.le)]; norm_num
theorem realInvCubeRoot_ne_zero {x : ℝ} (hx : 0 < x) : realInvCubeRoot x ≠ 0 := fun h0 =>
  inv_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') <| by
    have hc := realInvCubeRoot_cubed hx; rw [h0, zero_pow (by decide)] at hc; exact hc.symm

/-! ### Half-Frequency Index Set and Nyquist Frequency -/

/-- The half-frequency index set $\{1, \dots, \lfloor(d-1)/2\rfloor\} \subset \mathbb{Z}_d$. -/
def halfFreqs (d : ℕ) : Finset (ZMod d) :=
  (Finset.Icc 1 ((d - 1) / 2)).image (Nat.cast : ℕ → ZMod d)
theorem halfFreqs_def (d : ℕ) :
    halfFreqs d = (Finset.Icc 1 ((d - 1) / 2)).image (Nat.cast : ℕ → ZMod d) := by rfl
theorem mem_halfFreqs_iff {d : ℕ} [NeZero d] (k : ZMod d) :
    k ∈ halfFreqs d ↔ 1 ≤ k.val ∧ k.val ≤ (d - 1) / 2 := by
  rw [halfFreqs_def]; simp only [Finset.mem_image, Finset.mem_Icc]; constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; have hd := NeZero.pos d
    rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨ha1, ha2⟩
  · exact fun ⟨hk1, hk2⟩ => ⟨k.val, ⟨hk1, hk2⟩, ZMod.natCast_zmod_val k⟩
theorem halfFreqs_card (d : ℕ) [NeZero d] : (halfFreqs d).card = (d - 1) / 2 := by
  rw [halfFreqs_def, Finset.card_image_of_injOn (fun a ha b hb hab => ?_), Nat.card_Icc]; · omega
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; have hd := NeZero.pos d
  have hval := congr_arg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
theorem halfFreqs_ne_zero {d : ℕ} [NeZero d] {k : ZMod d} (hk : k ∈ halfFreqs d) : k ≠ 0 := by
  have h := (mem_halfFreqs_iff k).mp hk; rintro rfl; simp at h
theorem halfFreqs_not_mem_neg {d : ℕ} [NeZero d] {k : ZMod d} (hk : k ∈ halfFreqs d) :
    -k ∉ halfFreqs d := by
  have hk0 := halfFreqs_ne_zero hk; rw [mem_halfFreqs_iff] at hk ⊢
  rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h => False.elim (hk0 h)]
  have hlt := ZMod.val_lt k; omega
theorem halfFreqs_ne_neg {d : ℕ} [NeZero d] {k : ZMod d} (hk : k ∈ halfFreqs d) :
    k ≠ -k := fun h => halfFreqs_not_mem_neg hk (h ▸ hk)
theorem halfFreqs_mem_or_neg_mem {d : ℕ} [NeZero d] (hd : Odd d) {k : ZMod d} (hk : k ≠ 0) :
    k ∈ halfFreqs d ∨ -k ∈ halfFreqs d := by
  rcases hd with ⟨m, rfl⟩; rw [mem_halfFreqs_iff, mem_halfFreqs_iff, ZMod.neg_val,
    ite_eq_right_iff.mpr fun h => False.elim (hk h)]
  have hpos : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h => hk ((ZMod.val_eq_zero k).mp h)
  have hlt := ZMod.val_lt k; omega
private theorem sum_halfFreqs_ite_of_mem_or_neg {d : ℕ} [NeZero d] {M : Type*} [AddCommMonoid M]
    {k' : ZMod d} (hor : k' ∈ halfFreqs d ∨ -k' ∈ halfFreqs d) (v : M) :
    (∑ k ∈ halfFreqs d, if k' = k ∨ k' = -k then v else 0) = v := by
  rcases hor with hmem | hneg_mem
  · rw [Finset.sum_eq_single k' (fun k hk hne => by
      have h2 : k' ≠ -k := fun h =>
        halfFreqs_not_mem_neg hmem ((neg_eq_iff_eq_neg.mp h.symm) ▸ hk)
      simp only [Ne.symm hne, h2, or_self, ↓reduceIte]) (fun h => False.elim (h hmem))]; simp
  · rw [Finset.sum_eq_single (-k') (fun k hk hne => by
      have h1 : k' ≠ k := fun h => halfFreqs_not_mem_neg hk (h ▸ hneg_mem)
      have h2 : k' ≠ -k := fun h => hne (by rw [h, neg_neg])
      simp only [h1, h2, or_self, ↓reduceIte]) (fun h => False.elim (h hneg_mem))]; simp
theorem sum_halfFreqs_ite_eq_or_neg {d : ℕ} [NeZero d] (hd : Odd d) {M : Type*} [AddCommMonoid M]
    (k' : ZMod d) (hk' : k' ≠ 0) (v : M) :
    (∑ k ∈ halfFreqs d, if k' = k ∨ k' = -k then v else 0) = v :=
  sum_halfFreqs_ite_of_mem_or_neg (halfFreqs_mem_or_neg_mem hd hk') v

/-- The Nyquist frequency $\lfloor d / 2 \rfloor \in \mathbb{Z}_d$. -/
def nyquistFreq (d : ℕ) : ZMod d := ((d / 2 : ℕ) : ZMod d)
theorem nyquistFreq_def (d : ℕ) : nyquistFreq d = ((d / 2 : ℕ) : ZMod d) := by rfl
private theorem nyquistFreq_val {d : ℕ} [NeZero d] (hd : Even d) : (nyquistFreq d).val = d / 2 := by
  rcases hd with ⟨m, hm⟩; have hd_pos := NeZero.pos d
  rw [nyquistFreq_def, ZMod.val_natCast_of_lt (by omega)]
theorem nyquistFreq_ne_zero {d : ℕ} [NeZero d] (hd : Even d) : nyquistFreq d ≠ 0 := by
  have hval := nyquistFreq_val hd; rcases hd with ⟨m, hm⟩; have hd_pos := NeZero.pos d
  intro h0; rw [h0, ZMod.val_zero] at hval; omega
theorem neg_nyquistFreq {d : ℕ} (hd : Even d) : -nyquistFreq d = nyquistFreq d := by
  rcases hd with ⟨m, hm⟩; have hhalf : d / 2 + d / 2 = d := by omega
  exact neg_eq_iff_add_eq_zero.mpr
    (by rw [nyquistFreq_def, ← Nat.cast_add, hhalf, ZMod.natCast_self])
theorem nyquistFreq_not_mem_halfFreqs {d : ℕ} [NeZero d] (hd : Even d) :
    nyquistFreq d ∉ halfFreqs d := by
  rw [mem_halfFreqs_iff, nyquistFreq_val hd]; rcases hd with ⟨m, hm⟩; have := NeZero.pos d; omega
theorem halfFreqs_even_trichotomy {d : ℕ} [NeZero d] (hd : Even d) {k : ZMod d} (hk : k ≠ 0) :
    k ∈ halfFreqs d ∨ -k ∈ halfFreqs d ∨ k = nyquistFreq d := by
  rcases hd with ⟨m, hm⟩; have hd_pos := NeZero.pos d; have hlt := ZMod.val_lt k
  have hpos : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h => hk ((ZMod.val_eq_zero k).mp h)
  by_cases h1 : k.val ≤ (d - 1) / 2
  · exact Or.inl ((mem_halfFreqs_iff k).mpr ⟨hpos, h1⟩)
  · by_cases h2 : k.val = d / 2
    · exact Or.inr (Or.inr (by rw [nyquistFreq_def, ← h2, ZMod.natCast_zmod_val]))
    · refine Or.inr (Or.inl ?_)
      rw [mem_halfFreqs_iff, ZMod.neg_val, ite_eq_right_iff.mpr fun h => False.elim (hk h)]; omega

/-! ### Order-6 Composed Global Solutions (Odd and Even $d$) -/

/-- Order-$6$ per-frequency composed global solution $\mathbf{z}_{F6}$. -/
noncomputable def solF6 {d : ℕ} (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d)) (scale6 : ℂ) :
    WeightSpace (ZMod d) := scale6 • ∑ k ∈ halfFreqs d, (solZSyn k * solZNu k ν * y k)
theorem solF6_def {d : ℕ} (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d)) (scale6 : ℂ) :
    solF6 ν y scale6 = scale6 • ∑ k ∈ halfFreqs d, (solZSyn k * solZNu k ν * y k) := by rfl
theorem solF6_ord {d : ℕ} [NeZero d] (hd : Odd d) (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d))
    (scale6 : ℂ) (hy_ord : ∀ k ∈ halfFreqs d, (y k).ord = 1) :
    (solF6 ν y scale6).ord = 3 * (d - 1) := by
  have hsum : (∑ k ∈ halfFreqs d, ordHom (ZMod d) (solZSyn k * solZNu k ν * y k)) =
      ∑ _k ∈ halfFreqs d, 6 := Finset.sum_congr rfl fun k hk => by simp [hy_ord k hk]
  rw [solF6_def, WeightSpace.ord_smul, ← ordHom_apply, map_sum, hsum,
    Finset.sum_const, halfFreqs_card, smul_eq_mul]; rcases hd with ⟨m, rfl⟩; omega
private theorem cubic_smul_eval {K : Type*} [AddCommGroup K] {r : WeightSpace K →+* ℂ}
    (hr : r ∈ setRc K ∪ setRn K ∪ setRstar K) (α : ℂ) (z : WeightSpace K) :
    r (α • z) = α ^ 3 * r z := by
  rcases hr with (⟨k₁, k₂, k₃, _, rfl⟩ | ⟨p, _, k', k₃, rfl⟩) | ⟨p, _, m, k', k₃, _, rfl⟩
  · exact spCross_smul k₁ k₂ k₃ α z
  · exact spSelf_smul p k' (-k') k₃ α z
  · exact spSelf_smul p k' (m - k') k₃ α z
private theorem solF6_hasZeroSet {d : ℕ} [NeZero d] {ν : ℂ} (hν : ‖ν‖ = 1)
    (y : ZMod d → WeightSpace (ZMod d)) (scale6 : ℂ) :
    HasZeroSet (solF6 ν y scale6) (setRc (ZMod d) ∪ setRn (ZMod d) ∪ setRstar (ZMod d)) := by
  intro r hr; rw [solF6_def, cubic_smul_eval hr, map_sum, Finset.sum_eq_zero, mul_zero]
  intro k hk; rw [map_mul, solZSyn_mul_solZNu_hasZeroSet (halfFreqs_ne_neg hk) hν r hr, zero_mul]
private theorem sum_halfFreqs_spCross_solZSyn_mul_solZNu {d : ℕ} [NeZero d] {ν : ℂ} (hν : ‖ν‖ = 1)
    {y : ZMod d → WeightSpace (ZMod d)} (hy : ∀ k ∈ halfFreqs d, IsUnitWeight (y k))
    {k' : ZMod d} (hk' : k' ≠ 0) :
    ∑ k ∈ halfFreqs d, spCross k' k' k' (solZSyn k * solZNu k ν * y k) =
      ∑ k ∈ halfFreqs d, if k' = k ∨ k' = -k then (6 : ℂ) else 0 :=
  Finset.sum_congr rfl fun k hk => by
    rw [map_mul, (isUnitWeight_iff (y k)).mp (hy k hk) k' hk', mul_one,
      spCross_diag_solZSyn_mul_solZNu (halfFreqs_ne_neg hk) hν k']
theorem solF6_satisfiesSufficientGlobalCond {d : ℕ} [NeZero d] (hd : Odd d) {ν : ℂ} (hν : ‖ν‖ = 1)
    {y : ZMod d → WeightSpace (ZMod d)} (hy : ∀ k ∈ halfFreqs d, IsUnitWeight (y k))
    {scale6 : ℂ} (hscale6 : scale6 ^ 3 = (6 : ℂ)⁻¹) :
    SatisfiesSufficientGlobalCond (solF6 ν y scale6) := by
  have h0 := solF6_hasZeroSet hν y scale6; rw [satisfiesSufficientGlobalCond_iff]
  refine ⟨fun k' hk' => ?_, fun k₁ k₂ k₃ hne => h0 _ (Or.inl (Or.inl ⟨k₁, k₂, k₃, hne, rfl⟩)),
    fun p hp k' k₃ => h0 _ (Or.inl (Or.inr ⟨p, hp, k', k₃, rfl⟩)),
    fun p hp m k' k₃ hm => h0 _ (Or.inr ⟨p, hp, m, k', k₃, hm, rfl⟩)⟩
  rw [solF6_def, spCross_smul, map_sum, sum_halfFreqs_spCross_solZSyn_mul_solZNu hν hy hk',
    sum_halfFreqs_ite_eq_or_neg hd k' hk' (6 : ℂ), hscale6]; norm_num
theorem solF6_spectralLoss_eq_zero {d : ℕ} [NeZero d] (hd : Odd d) {ν : ℂ} (hν : ‖ν‖ = 1)
    {y : ZMod d → WeightSpace (ZMod d)} (hy : ∀ k ∈ halfFreqs d, IsUnitWeight (y k))
    {scale6 : ℂ} (hscale6 : scale6 ^ 3 = (6 : ℂ)⁻¹) :
    spectralLoss (solF6 ν y scale6) = 0 ∧ spectralLossReal (solF6 ν y scale6) = 0 :=
  let hc := solF6_satisfiesSufficientGlobalCond hd hν hy hscale6
  ⟨spectralLoss_eq_zero_of_sufficient hc, spectralLossReal_eq_zero_of_sufficient hc⟩

/-- Canonical real-scaled order-$6$ global solution $\mathbf{z}_{F6}$ with scale $6^{-1/3}$. -/
noncomputable def solF6Real {d : ℕ} (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d)) :
    WeightSpace (ZMod d) := solF6 ν y (realInvCubeRoot 6)
theorem solF6Real_def {d : ℕ} (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d)) :
    solF6Real ν y = solF6 ν y (realInvCubeRoot 6) := by rfl
theorem solF6Real_ord {d : ℕ} [NeZero d] (hd : Odd d) (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d))
    (hy_ord : ∀ k ∈ halfFreqs d, (y k).ord = 1) : (solF6Real ν y).ord = 3 * (d - 1) :=
  solF6_ord hd ν y (realInvCubeRoot 6) hy_ord
theorem solF6Real_isHermitian {d : ℕ} [NeZero d] (ν : ℂ) {y : ZMod d → WeightSpace (ZMod d)}
    (hy_herm : ∀ k ∈ halfFreqs d, (y k).IsHermitian) : (solF6Real ν y).IsHermitian :=
  WeightSpace.IsHermitian.smul_of_star_eq (star_realInvCubeRoot 6) <|
    WeightSpace.IsHermitian.sum _ _ fun k hk => ((solZSyn_isHermitian (halfFreqs_ne_neg hk)).mul
      (solZNu_isHermitian (halfFreqs_ne_neg hk) ν)).mul (hy_herm k hk)
theorem solF6Real_isZeroDC {d : ℕ} [NeZero d] (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d)) :
    (solF6Real ν y).IsZeroDC :=
  WeightSpace.IsZeroDC.smul _ <| WeightSpace.IsZeroDC.sum _ _ fun k hk =>
    ((solZSyn_isZeroDC (halfFreqs_ne_zero hk)).mul_left (solZNu k ν)).mul_left (y k)
theorem solF6Real_satisfiesSufficientGlobalCond {d : ℕ} [NeZero d] (hd : Odd d) {ν : ℂ}
    (hν : ‖ν‖ = 1) {y : ZMod d → WeightSpace (ZMod d)}
    (hy_unit : ∀ k ∈ halfFreqs d, IsUnitWeight (y k)) :
    SatisfiesSufficientGlobalCond (solF6Real ν y) :=
  solF6_satisfiesSufficientGlobalCond hd hν hy_unit
    (by simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 6))
theorem solF6Real_spatialLoss_eq_zero {d : ℕ} [NeZero d] (hd : Odd d) {ν : ℂ} (hν : ‖ν‖ = 1)
    {y : ZMod d → WeightSpace (ZMod d)} (hy_unit : ∀ k ∈ halfFreqs d, IsUnitWeight (y k))
    (hy_herm : ∀ k ∈ halfFreqs d, (y k).IsHermitian) :
    spatialLoss (ZMod.stdAddCharEquiv d) (solF6Real ν y) = 0 :=
  spatialLoss_eq_zero_of_sufficient (ZMod.stdAddCharEquiv d)
    (solF6Real_isHermitian ν hy_herm) (solF6Real_isZeroDC ν y)
    (solF6Real_satisfiesSufficientGlobalCond hd hν hy_unit)
theorem solF6Real_unit_one_spatialLoss_eq_zero {d : ℕ} [NeZero d] (hd : Odd d) {ν : ℂ}
    (hν : ‖ν‖ = 1) :
    (solF6Real ν (fun _ : ZMod d => 1)).ord = 3 * (d - 1) ∧
      SatisfiesSufficientGlobalCond (solF6Real ν (fun _ : ZMod d => 1)) ∧
      spatialLoss (ZMod.stdAddCharEquiv d) (solF6Real ν (fun _ : ZMod d => 1)) = 0 :=
  ⟨solF6Real_ord hd ν _ (fun _ _ => WeightSpace.ord_one _),
    solF6Real_satisfiesSufficientGlobalCond hd hν (fun _ _ => isUnitWeight_one _),
    solF6Real_spatialLoss_eq_zero hd hν (fun _ _ => isUnitWeight_one _)
      (fun _ _ => WeightSpace.isHermitian_one _)⟩

/-! #### Self-Conjugate Nyquist Partial Solution and Even-$d$ Order-6 Construction -/

private theorem sfFactor_of_selfConj {K : Type*} [Neg K] [DecidableEq K] {k : K} (hself : -k = k)
    (k' : K) (v : ℂ) : sfFactor k k' v = if k' = k then v else 0 := by
  rw [sfFactor_def, hself]; by_cases hk' : k' = k <;> simp [hk']
private theorem singleFreqGen_selfConj_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hself : -k = k) {a b c : ℂ} (ha : star a = a) (hb : star b = b) (hc : star c = c) :
    (singleFreqGen k a b c).IsHermitian := by
  rw [singleFreqGen_def, WeightSpace.isHermitian_ofRaw, RawWeight.isHermitian_iff]; intro p k' j
  rw [singleFreqRaw_def, singleFreqRaw_def, sfFactor_of_selfConj hself, sfFactor_of_selfConj hself]
  by_cases hk' : k' = k
  · subst hk'; cases p <;> simp [hself, ha, hb, hc]
  · simp [hk', show -k' ≠ k from fun h => hk' (by rw [← neg_neg k', h, hself])]
theorem solZUOne_selfConj_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K}
    (hself : -k = k) : (solZUOne k).IsHermitian := by
  rw [solZUOne_def, genUOne_def, genOne_def]
  exact (singleFreqGen_selfConj_isHermitian hself (by simp) (by simp) (by simp)).add
    (singleFreqGen_selfConj_isHermitian hself (by simp) (by simp) (by simp))
theorem solZUOne_selfConj_hasZeroSet {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K}
    (hself : -k = k) : HasZeroSet (solZUOne k) (setRc K ∪ setRn K ∪ setRstar K) := by
  have hself_all : ∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
      ∀ k₁ k₂ k₃ : K, spSelf p k₁ k₂ k₃ (solZUOne k) = 0 := fun p hp k₁ k₂ k₃ => by
    rw [solZUOne_def, genUOne_def, genOne_def, map_add, spSelf_singleFreqGen, spSelf_singleFreqGen]
    simp only [sfFactor_of_selfConj hself]
    by_cases h1 : k₁ = k <;> by_cases h2 : k₂ = k <;> by_cases h3 : k₃ = k
    · rcases hp with rfl | rfl <;> simp [h1, h2, h3]
    all_goals simp [h1, h2, h3]
  rintro r ((⟨k₁, k₂, k₃, hne, rfl⟩ | ⟨p, hp, k', k₃, rfl⟩) | ⟨p, hp, m, k', k₃, _, rfl⟩)
  · rw [solZUOne_def, genUOne_def, genOne_def, map_add, spCross_singleFreqGen,
      spCross_singleFreqGen]; simp only [sfFactor_of_selfConj hself]
    by_cases h1 : k₁ = k <;> by_cases h2 : k₂ = k <;> by_cases h3 : k₃ = k
    · exact False.elim (hne ⟨h1.trans h2.symm, h2.trans h3.symm⟩)
    all_goals simp [h1, h2, h3]
  · exact hself_all p hp k' (-k') k₃
  · exact hself_all p hp k' (m - k') k₃
theorem solZUOne_selfConj_spCross_diag {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K}
    (hself : -k = k) (k' : K) : spCross k' k' k' (solZUOne k) = if k' = k then 2 else 0 := by
  rw [solZUOne_def, genUOne_def, genOne_def, map_add, spCross_singleFreqGen, spCross_singleFreqGen]
  simp only [sfFactor_of_selfConj hself]; by_cases hk' : k' = k <;> simp [hk']; norm_num
theorem solZUOne_selfConj_props {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K}
    (hk0 : k ≠ 0) (hself : -k = k) :
    (solZUOne k).ord = 2 ∧ (solZUOne k).IsHermitian ∧ (solZUOne k).IsZeroDC ∧
      HasZeroSet (solZUOne k) (setRc K ∪ setRn K ∪ setRstar K) ∧
      ∀ k' : K, spCross k' k' k' (solZUOne k) = if k' = k then 2 else 0 :=
  ⟨solZUOne_ord k, solZUOne_selfConj_isHermitian hself, solZUOne_isZeroDC hk0,
    solZUOne_selfConj_hasZeroSet hself, solZUOne_selfConj_spCross_diag hself⟩

/-- Even-$d$ order-$6$ global solution augmenting the `halfFreqs d` sum with the Nyquist term. -/
noncomputable def solF6Even {d : ℕ} (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d)) :
    WeightSpace (ZMod d) :=
  realInvCubeRoot 6 • (∑ k ∈ halfFreqs d, (solZSyn k * solZNu k ν * y k)) +
    realInvCubeRoot 2 • (solZUOne (nyquistFreq d) * y (nyquistFreq d))
theorem solF6Even_def {d : ℕ} (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d)) :
    solF6Even ν y = realInvCubeRoot 6 • (∑ k ∈ halfFreqs d, (solZSyn k * solZNu k ν * y k)) +
      realInvCubeRoot 2 • (solZUOne (nyquistFreq d) * y (nyquistFreq d)) := by rfl
theorem solF6Even_ord {d : ℕ} [NeZero d] (hd : Even d) (ν : ℂ) (y : ZMod d → WeightSpace (ZMod d))
    (hy_ord : ∀ k ∈ halfFreqs d, (y k).ord = 1) (hy_nyq_ord : (y (nyquistFreq d)).ord = 1) :
    (solF6Even ν y).ord = 3 * d - 4 := by
  have hsum : (∑ k ∈ halfFreqs d, ordHom (ZMod d) (solZSyn k * solZNu k ν * y k)) =
      ∑ _k ∈ halfFreqs d, 6 := Finset.sum_congr rfl fun k hk => by simp [hy_ord k hk]
  rw [solF6Even_def, WeightSpace.ord_add, WeightSpace.ord_smul, WeightSpace.ord_smul,
    WeightSpace.ord_mul, solZUOne_ord, hy_nyq_ord, mul_one, ← ordHom_apply, map_sum, hsum,
    Finset.sum_const, halfFreqs_card, smul_eq_mul]
  rcases hd with ⟨m, hm⟩; have := NeZero.pos d; omega
theorem solF6Even_isHermitian {d : ℕ} [NeZero d] (hd : Even d) (ν : ℂ)
    {y : ZMod d → WeightSpace (ZMod d)} (hy_herm : ∀ k ∈ halfFreqs d, (y k).IsHermitian)
    (hy_nyq_herm : (y (nyquistFreq d)).IsHermitian) : (solF6Even ν y).IsHermitian :=
  (solF6Real_isHermitian ν hy_herm).add <| WeightSpace.IsHermitian.smul_of_star_eq
    (star_realInvCubeRoot 2) ((solZUOne_selfConj_isHermitian (neg_nyquistFreq hd)).mul hy_nyq_herm)
theorem solF6Even_isZeroDC {d : ℕ} [NeZero d] (hd : Even d) (ν : ℂ)
    (y : ZMod d → WeightSpace (ZMod d)) : (solF6Even ν y).IsZeroDC :=
  (solF6Real_isZeroDC ν y).add <| WeightSpace.IsZeroDC.smul _
    ((solZUOne_isZeroDC (nyquistFreq_ne_zero hd)).mul_left (y (nyquistFreq d)))
theorem solF6Even_satisfiesSufficientGlobalCond {d : ℕ} [NeZero d] (hd : Even d) {ν : ℂ}
    (hν : ‖ν‖ = 1) {y : ZMod d → WeightSpace (ZMod d)}
    (hy_unit : ∀ k ∈ halfFreqs d, IsUnitWeight (y k))
    (hy_nyq_unit : IsUnitWeight (y (nyquistFreq d))) :
    SatisfiesSufficientGlobalCond (solF6Even ν y) := by
  have hc6 : (realInvCubeRoot 6) ^ 3 = (6 : ℂ)⁻¹ := by
    simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 6)
  have hc2 : (realInvCubeRoot 2) ^ 3 = (2 : ℂ)⁻¹ := by
    simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 2)
  have hself := neg_nyquistFreq hd
  have h0 : HasZeroSet (solF6Even ν y) (setRc (ZMod d) ∪ setRn (ZMod d) ∪ setRstar (ZMod d)) :=
    fun r hr => by
      rw [solF6Even_def, ← solF6_def, map_add, solF6_hasZeroSet hν y _ r hr, zero_add,
        cubic_smul_eval hr, map_mul, solZUOne_selfConj_hasZeroSet hself r hr, zero_mul, mul_zero]
  rw [satisfiesSufficientGlobalCond_iff]
  refine ⟨fun k' hk' => ?_, fun k₁ k₂ k₃ hne => h0 _ (Or.inl (Or.inl ⟨k₁, k₂, k₃, hne, rfl⟩)),
    fun p hp k' k₃ => h0 _ (Or.inl (Or.inr ⟨p, hp, k', k₃, rfl⟩)),
    fun p hp m k' k₃ hm => h0 _ (Or.inr ⟨p, hp, m, k', k₃, hm, rfl⟩)⟩
  rw [solF6Even_def, map_add, spCross_smul, spCross_smul, map_sum, map_mul,
    solZUOne_selfConj_spCross_diag hself k', (isUnitWeight_iff _).mp hy_nyq_unit k' hk', mul_one,
    sum_halfFreqs_spCross_solZSyn_mul_solZNu hν hy_unit hk', hc6, hc2]
  rcases halfFreqs_even_trichotomy hd hk' with hmem | hneg_mem | rfl
  · have hne : k' ≠ nyquistFreq d := fun h => nyquistFreq_not_mem_halfFreqs hd (h ▸ hmem)
    rw [sum_halfFreqs_ite_of_mem_or_neg (Or.inl hmem)]; simp [hne]
  · have hne : k' ≠ nyquistFreq d := fun h =>
      nyquistFreq_not_mem_halfFreqs hd (by rw [← hself, ← h]; exact hneg_mem)
    rw [sum_halfFreqs_ite_of_mem_or_neg (Or.inr hneg_mem)]; simp [hne]
  · have hz : ∀ k ∈ halfFreqs d, nyquistFreq d ≠ k ∧ nyquistFreq d ≠ -k := fun k hk =>
      ⟨fun h => nyquistFreq_not_mem_halfFreqs hd (h ▸ hk),
       fun h => nyquistFreq_not_mem_halfFreqs hd
         ((by rw [← hself, h, neg_neg] : nyquistFreq d = k) ▸ hk)⟩
    rw [Finset.sum_eq_zero fun k hk => by simp [(hz k hk).1, (hz k hk).2]]; simp
theorem solF6Even_spatialLoss_eq_zero {d : ℕ} [NeZero d] (hd : Even d) {ν : ℂ} (hν : ‖ν‖ = 1)
    {y : ZMod d → WeightSpace (ZMod d)} (hy_unit : ∀ k ∈ halfFreqs d, IsUnitWeight (y k))
    (hy_nyq_unit : IsUnitWeight (y (nyquistFreq d)))
    (hy_herm : ∀ k ∈ halfFreqs d, (y k).IsHermitian)
    (hy_nyq_herm : (y (nyquistFreq d)).IsHermitian) :
    spatialLoss (ZMod.stdAddCharEquiv d) (solF6Even ν y) = 0 :=
  spatialLoss_eq_zero_of_sufficient (ZMod.stdAddCharEquiv d)
    (solF6Even_isHermitian hd ν hy_herm hy_nyq_herm) (solF6Even_isZeroDC hd ν y)
    (solF6Even_satisfiesSufficientGlobalCond hd hν hy_unit hy_nyq_unit)
theorem solF6Even_unit_one_spatialLoss_eq_zero {d : ℕ} [NeZero d] (hd : Even d) {ν : ℂ}
    (hν : ‖ν‖ = 1) :
    (solF6Even ν (fun _ : ZMod d => 1)).ord = 3 * d - 4 ∧
      SatisfiesSufficientGlobalCond (solF6Even ν (fun _ : ZMod d => 1)) ∧
      spatialLoss (ZMod.stdAddCharEquiv d) (solF6Even ν (fun _ : ZMod d => 1)) = 0 :=
  ⟨solF6Even_ord hd ν _ (fun _ _ => WeightSpace.ord_one _) (WeightSpace.ord_one _),
    solF6Even_satisfiesSufficientGlobalCond hd hν (fun _ _ => isUnitWeight_one _)
      (isUnitWeight_one _),
    solF6Even_spatialLoss_eq_zero hd hν (fun _ _ => isUnitWeight_one _) (isUnitWeight_one _)
      (fun _ _ => WeightSpace.isHermitian_one _) (WeightSpace.isHermitian_one _)⟩

/-! ### Perfect Memorization Global Solutions and Spatial Delta Weights -/

private theorem sum_fin_stdAddChar_mul {d : ℕ} [NeZero d] (b : ZMod d) :
    (∑ j : Fin d, ZMod.stdAddChar ((j.val : ZMod d) * b)) = if b = 0 then (d : ℂ) else 0 := by
  have hbij : (∑ j : Fin d, ZMod.stdAddChar ((j.val : ZMod d) * b)) =
        ∑ x : ZMod d, ZMod.stdAddChar (x * b) := by
    refine Fintype.sum_bijective (fun j : Fin d => (j.val : ZMod d)) ?_ _ _ (fun _ => rfl)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h => ?_, by simp⟩
    have hval := congr_arg ZMod.val h
    rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hval
    exact Fin.ext hval
  rw [hbij, AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar d)]; split_ifs <;> simp [ZMod.card]

private theorem sum_stdAddChar_triple {d : ℕ} [NeZero d] (a b c : ZMod d) :
    (∑ j : Fin d, ZMod.stdAddChar ((j.val : ZMod d) * a) *
        ZMod.stdAddChar ((j.val : ZMod d) * b) * ZMod.stdAddChar (-((j.val : ZMod d) * c))) =
      if a + b = c then (d : ℂ) else 0 := by
  have h : ∀ j : Fin d, ZMod.stdAddChar ((j.val : ZMod d) * a) *
      ZMod.stdAddChar ((j.val : ZMod d) * b) * ZMod.stdAddChar (-((j.val : ZMod d) * c)) =
      ZMod.stdAddChar ((j.val : ZMod d) * (a + b - c)) := fun j => by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [h, sum_fin_stdAddChar_mul]; split_ifs <;> simp_all [sub_eq_zero]

/-- Raw order-$1$ tensor for $\mathbf{u}_\alpha$. -/
noncomputable def rawUAlpha (d : ℕ) [NeZero d] : RawWeight (ZMod d) 1 :=
  fun p k _ => if k = 0 then 0 else paramTriple (ZMod.stdAddChar k) 1 (ZMod.stdAddChar (-k)) p
/-- Raw order-$1$ tensor for $\mathbf{u}_\beta$. -/
noncomputable def rawUBeta (d : ℕ) [NeZero d] : RawWeight (ZMod d) 1 :=
  fun p k _ => if k = 0 then 0 else paramTriple 1 (ZMod.stdAddChar k) (ZMod.stdAddChar (-k)) p
/-- The order-$1$ multi-frequency generator $\mathbf{u}_\alpha \in \mathcal{Z}$. -/
noncomputable def genUAlpha (d : ℕ) [NeZero d] : WeightSpace (ZMod d) :=
  WeightSpace.ofRaw (rawUAlpha d)
theorem genUAlpha_def (d : ℕ) [NeZero d] : genUAlpha d = WeightSpace.ofRaw (rawUAlpha d) := by rfl
/-- The order-$1$ multi-frequency generator $\mathbf{u}_\beta \in \mathcal{Z}$. -/
noncomputable def genUBeta (d : ℕ) [NeZero d] : WeightSpace (ZMod d) :=
  WeightSpace.ofRaw (rawUBeta d)
theorem genUBeta_def (d : ℕ) [NeZero d] : genUBeta d = WeightSpace.ofRaw (rawUBeta d) := by rfl
/-- Raw order-$d$ tensor for $\mathbf{z}_\alpha$. -/
noncomputable def rawZAlpha (d : ℕ) [NeZero d] : RawWeight (ZMod d) d := fun p k j =>
  if k = 0 then 0 else paramTriple (ZMod.stdAddChar ((j.val : ZMod d) * k)) 1
    (ZMod.stdAddChar (-((j.val : ZMod d) * k))) p
/-- Raw order-$d$ tensor for $\mathbf{z}_\beta$. -/
noncomputable def rawZBeta (d : ℕ) [NeZero d] : RawWeight (ZMod d) d := fun p k j =>
  if k = 0 then 0 else paramTriple 1 (ZMod.stdAddChar ((j.val : ZMod d) * k))
    (ZMod.stdAddChar (-((j.val : ZMod d) * k))) p
/-- The order-$d$ partial solution $\mathbf{z}_\alpha \in \mathcal{Z}$. -/
noncomputable def solZAlpha (d : ℕ) [NeZero d] : WeightSpace (ZMod d) :=
  WeightSpace.ofRaw (rawZAlpha d)
/-- The order-$d$ partial solution $\mathbf{z}_\beta \in \mathcal{Z}$. -/
noncomputable def solZBeta (d : ℕ) [NeZero d] : WeightSpace (ZMod d) :=
  WeightSpace.ofRaw (rawZBeta d)
theorem solZAlpha_def (d : ℕ) [NeZero d] : solZAlpha d = WeightSpace.ofRaw (rawZAlpha d) := by rfl
theorem solZBeta_def (d : ℕ) [NeZero d] : solZBeta d = WeightSpace.ofRaw (rawZBeta d) := by rfl
/-- Order-$d^2$ perfect memorization solution $\mathbf{z}_M$. -/
noncomputable def solPerfectMem (d : ℕ) [NeZero d] (scaleM : ℂ) : WeightSpace (ZMod d) :=
  scaleM • (solZAlpha d * solZBeta d)
theorem solPerfectMem_def (d : ℕ) [NeZero d] (scaleM : ℂ) :
    solPerfectMem d scaleM = scaleM • (solZAlpha d * solZBeta d) := by rfl
/-- Explicit raw order-$d^2$ weight tensor for $\mathbf{z}_M$. -/
noncomputable def rawPerfectMem (d : ℕ) [NeZero d] (scaleM : ℂ) : RawWeight (ZMod d) (d * d) :=
  RawWeight.smul scaleM (RawWeight.mul (rawZAlpha d) (rawZBeta d))
theorem solPerfectMem_eq_ofRaw (d : ℕ) [NeZero d] (scaleM : ℂ) :
    solPerfectMem d scaleM = WeightSpace.ofRaw (rawPerfectMem d scaleM) := by rfl
theorem rawPerfectMem_apply {d : ℕ} [NeZero d] (scaleM : ℂ) {k : ZMod d} (hk : k ≠ 0)
    (j₁ j₂ : Fin d) :
    let j := finProdFinEquiv (j₁, j₂)
    rawPerfectMem d scaleM .a k j = scaleM * ZMod.stdAddChar ((j₁.val : ZMod d) * k) ∧
    rawPerfectMem d scaleM .b k j = scaleM * ZMod.stdAddChar ((j₂.val : ZMod d) * k) ∧
    rawPerfectMem d scaleM .c k j =
      scaleM * ZMod.stdAddChar (-(((j₁.val : ZMod d) + (j₂.val : ZMod d)) * k)) := by
  dsimp only
  simp only [rawPerfectMem, RawWeight.smul_apply, RawWeight.mul_finProdFinEquiv, rawZAlpha,
    rawZBeta, hk, ↓reduceIte, paramTriple_a, paramTriple_b, paramTriple_c, mul_one, one_mul]
  refine ⟨True.intro, True.intro, ?_⟩
  rw [add_mul, neg_add, AddChar.map_add_eq_mul]

private theorem evalSP_ofRaw_eq_sum_pow {d : ℕ} (rawU : RawWeight (ZMod d) 1)
    (rawZ : RawWeight (ZMod d) d)
    (hpow : ∀ (p : ParamIndex) {k : ZMod d}, k ≠ 0 → ∀ j : Fin d,
      rawZ p k j = (rawU p k 0) ^ j.val)
    (idx : SumPotentialIdx (ZMod d)) (hidx : ∀ pk ∈ idx, pk.2 ≠ 0) :
    sumPotentialHom idx (WeightSpace.ofRaw rawZ) =
      sumPotentialHom idx (∑ j ∈ Finset.range d, (WeightSpace.ofRaw rawU) ^ j) := by
  change (∑ j : Fin d, (idx.map fun pk => rawZ pk.1 pk.2 j).prod) = _
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, show sumPotentialHom idx (WeightSpace.ofRaw rawU) =
    (idx.map fun pk => rawU pk.1 pk.2 0).prod from by
    change (∑ j0 : Fin 1, (idx.map fun pk => rawU pk.1 pk.2 j0).prod) = _; rw [Fin.sum_univ_one]]
  induction idx with
  | nil => simp
  | cons pk tl ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_pow,
      ih (fun pk' h => hidx pk' (List.mem_cons_of_mem pk h)),
      hpow pk.1 (hidx pk List.mem_cons_self)]
theorem evalSP_solZAlpha_eq_sum_pow {d : ℕ} [NeZero d] (idx : SumPotentialIdx (ZMod d))
    (hidx : ∀ pk ∈ idx, pk.2 ≠ 0) : sumPotentialHom idx (solZAlpha d) =
      sumPotentialHom idx (∑ j ∈ Finset.range d, (genUAlpha d) ^ j) := by
  rw [solZAlpha_def, genUAlpha_def]
  refine evalSP_ofRaw_eq_sum_pow _ _ (fun p k hk j => ?_) idx hidx
  cases p <;> simp [rawZAlpha, rawUAlpha, hk, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
theorem evalSP_solZBeta_eq_sum_pow {d : ℕ} [NeZero d] (idx : SumPotentialIdx (ZMod d))
    (hidx : ∀ pk ∈ idx, pk.2 ≠ 0) : sumPotentialHom idx (solZBeta d) =
      sumPotentialHom idx (∑ j ∈ Finset.range d, (genUBeta d) ^ j) := by
  rw [solZBeta_def, genUBeta_def]
  refine evalSP_ofRaw_eq_sum_pow _ _ (fun p k hk j => ?_) idx hidx
  cases p <;> simp [rawZBeta, rawUBeta, hk, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

@[simp] theorem solZAlpha_ord (d : ℕ) [NeZero d] : (solZAlpha d).ord = d := by rfl
@[simp] theorem solZBeta_ord (d : ℕ) [NeZero d] : (solZBeta d).ord = d := by rfl
@[simp] theorem solPerfectMem_ord (d : ℕ) [NeZero d] (scaleM : ℂ) :
    (solPerfectMem d scaleM).ord = d ^ 2 := by simp [solPerfectMem_def, sq]
private theorem stdAddChar_neg_eq_star {d : ℕ} [NeZero d] (x : ZMod d) :
    ZMod.stdAddChar (-x) = star (ZMod.stdAddChar x) := by
  rw [← AddChar.neg_apply, char_neg_apply_eq_star]
theorem solZAlpha_isHermitian (d : ℕ) [NeZero d] : (solZAlpha d).IsHermitian := by
  rw [solZAlpha_def, WeightSpace.isHermitian_ofRaw, RawWeight.isHermitian_iff]; intro p k j
  by_cases hk : k = 0 <;> [simp [rawZAlpha, hk];
    (cases p <;> simp [rawZAlpha, hk, neg_ne_zero.mpr hk, mul_neg, stdAddChar_neg_eq_star])]
theorem solZAlpha_isZeroDC (d : ℕ) [NeZero d] : (solZAlpha d).IsZeroDC := by
  rw [solZAlpha_def, WeightSpace.isZeroDC_ofRaw, RawWeight.isZeroDC_iff]; simp [rawZAlpha]
theorem solZBeta_isHermitian (d : ℕ) [NeZero d] : (solZBeta d).IsHermitian := by
  rw [solZBeta_def, WeightSpace.isHermitian_ofRaw, RawWeight.isHermitian_iff]; intro p k j
  by_cases hk : k = 0 <;> [simp [rawZBeta, hk];
    (cases p <;> simp [rawZBeta, hk, neg_ne_zero.mpr hk, mul_neg, stdAddChar_neg_eq_star])]
theorem solZBeta_isZeroDC (d : ℕ) [NeZero d] : (solZBeta d).IsZeroDC := by
  rw [solZBeta_def, WeightSpace.isZeroDC_ofRaw, RawWeight.isZeroDC_iff]; simp [rawZBeta]

theorem spCross_solZAlpha {d : ℕ} [NeZero d] (k₁ k₂ k : ZMod d) :
    spCross k₁ k₂ k (solZAlpha d) = if k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k ≠ 0 ∧ k₁ = k then (d : ℂ) else 0 := by
  rw [solZAlpha_def, spCross_ofRaw]; by_cases h0 : k₁ = 0 ∨ k₂ = 0 ∨ k = 0
  · rcases h0 with rfl | rfl | rfl <;> simp [rawZAlpha]
  · push Not at h0; rcases h0 with ⟨hk₁, hk₂, hk⟩; have h := sum_stdAddChar_triple k₁ 0 k
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, add_zero] at h
    simp [rawZAlpha, hk₁, hk₂, hk, h]
theorem spSelf_solZAlpha {d : ℕ} [NeZero d] (p : ParamIndex) (k₁ k₂ k : ZMod d) :
    spSelf p k₁ k₂ k (solZAlpha d) =
      if k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k ≠ 0 then match p with
        | .a => if k₁ + k₂ = k then (d : ℂ) else 0 | .b => 0
        | .c => if -k₁ - k₂ = k then (d : ℂ) else 0
      else 0 := by
  rw [solZAlpha_def, spSelf_ofRaw]; by_cases h0 : k₁ = 0 ∨ k₂ = 0 ∨ k = 0
  · rcases h0 with rfl | rfl | rfl <;> simp [rawZAlpha]
  · push Not at h0; rcases h0 with ⟨hk₁, hk₂, hk⟩
    simp only [ne_eq, hk₁, hk₂, hk, not_false_eq_true, and_self, ↓reduceIte]; cases p
    · simpa [rawZAlpha, hk₁, hk₂, hk] using sum_stdAddChar_triple k₁ k₂ k
    · have h := sum_stdAddChar_triple (0 : ZMod d) 0 k
      simp only [mul_zero, AddChar.map_zero_eq_one, add_zero, Eq.comm (a := (0 : ZMod d)), hk,
        ↓reduceIte] at h; simpa [rawZAlpha, hk₁, hk₂, hk] using h
    · simpa [rawZAlpha, hk₁, hk₂, hk, mul_neg, sub_eq_add_neg] using
        sum_stdAddChar_triple (-k₁) (-k₂) k
theorem spCross_solZBeta {d : ℕ} [NeZero d] (k₁ k₂ k : ZMod d) :
    spCross k₁ k₂ k (solZBeta d) = if k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k ≠ 0 ∧ k₂ = k then (d : ℂ) else 0 := by
  rw [solZBeta_def, spCross_ofRaw]; by_cases h0 : k₁ = 0 ∨ k₂ = 0 ∨ k = 0
  · rcases h0 with rfl | rfl | rfl <;> simp [rawZBeta]
  · push Not at h0; rcases h0 with ⟨hk₁, hk₂, hk⟩; have h := sum_stdAddChar_triple 0 k₂ k
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, zero_add] at h
    simp [rawZBeta, hk₁, hk₂, hk, h]
theorem spSelf_solZBeta {d : ℕ} [NeZero d] (p : ParamIndex) (k₁ k₂ k : ZMod d) :
    spSelf p k₁ k₂ k (solZBeta d) =
      if k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k ≠ 0 then match p with
        | .a => 0 | .b => if k₁ + k₂ = k then (d : ℂ) else 0
        | .c => if -k₁ - k₂ = k then (d : ℂ) else 0
      else 0 := by
  rw [solZBeta_def, spSelf_ofRaw]; by_cases h0 : k₁ = 0 ∨ k₂ = 0 ∨ k = 0
  · rcases h0 with rfl | rfl | rfl <;> simp [rawZBeta]
  · push Not at h0; rcases h0 with ⟨hk₁, hk₂, hk⟩
    simp only [ne_eq, hk₁, hk₂, hk, not_false_eq_true, and_self, ↓reduceIte]; cases p
    · have h := sum_stdAddChar_triple (0 : ZMod d) 0 k
      simp only [mul_zero, AddChar.map_zero_eq_one, add_zero, Eq.comm (a := (0 : ZMod d)), hk,
        ↓reduceIte] at h; simpa [rawZBeta, hk₁, hk₂, hk] using h
    · simpa [rawZBeta, hk₁, hk₂, hk] using sum_stdAddChar_triple k₁ k₂ k
    · simpa [rawZBeta, hk₁, hk₂, hk, mul_neg, sub_eq_add_neg] using
        sum_stdAddChar_triple (-k₁) (-k₂) k

theorem solZAlpha_zero_props (d : ℕ) [NeZero d] :
    (∀ k₁ k₂ k : ZMod d, k₁ ≠ k → spCross k₁ k₂ k (solZAlpha d) = 0) ∧
    HasZeroSet (solZAlpha d) (setRn (ZMod d)) ∧
    (∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
      ∀ m k' k : ZMod d, (p = .b ∨ m ≠ k) → spSelf p k' (m - k') k (solZAlpha d) = 0) := by
  refine ⟨fun k₁ k₂ k hne => by rw [spCross_solZAlpha]; simp [hne],
    fun r ⟨p, hp, k', k, hr⟩ => ?_, fun p hp m k' k hcond => ?_⟩
  · subst hr; rw [spSelf_solZAlpha]; rcases hp with rfl | rfl <;> (split_ifs <;> simp_all [Eq.comm])
  · rw [spSelf_solZAlpha]; rcases hp with rfl | rfl <;>
      [rcases hcond with hpb | hne <;> [cases hpb; simp [hne]]; simp]
theorem solZBeta_zero_props (d : ℕ) [NeZero d] :
    (∀ k₁ k₂ k : ZMod d, k₂ ≠ k → spCross k₁ k₂ k (solZBeta d) = 0) ∧
    HasZeroSet (solZBeta d) (setRn (ZMod d)) ∧
    (∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
      ∀ m k' k : ZMod d, (p = .a ∨ m ≠ k) → spSelf p k' (m - k') k (solZBeta d) = 0) := by
  refine ⟨fun k₁ k₂ k hne => by rw [spCross_solZBeta]; simp [hne],
    fun r ⟨p, hp, k', k, hr⟩ => ?_, fun p hp m k' k hcond => ?_⟩
  · subst hr; rw [spSelf_solZBeta]; rcases hp with rfl | rfl <;> (split_ifs <;> simp_all [Eq.comm])
  · rw [spSelf_solZBeta]; rcases hp with rfl | rfl <;>
      [simp; (rcases hcond with hpa | hne <;> [cases hpa; simp [hne]])]

theorem solPerfectMem_satisfiesSufficientGlobalCond (d : ℕ) [NeZero d] {scaleM : ℂ}
    (hscaleM : scaleM ^ 3 = ((d : ℂ) ^ 2)⁻¹) :
    SatisfiesSufficientGlobalCond (solPerfectMem d scaleM) := by
  rw [satisfiesSufficientGlobalCond_iff]
  have ha := solZAlpha_zero_props d; have hb := solZBeta_zero_props d
  refine ⟨fun k hk => ?_, fun k₁ k₂ k hne => ?_, fun p hp k' k => ?_, fun p hp m k' k _ => ?_⟩
  · rw [solPerfectMem_def, spCross_smul, map_mul, spCross_solZAlpha, spCross_solZBeta]
    simp only [hk, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hscaleM]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d); field_simp [hd0]
  · rw [solPerfectMem_def, spCross_smul, map_mul]; by_cases hk₁ : k₁ = k <;>
      [rw [hb.1 k₁ k₂ k (fun h => hne ⟨hk₁.trans h.symm, h⟩), mul_zero, mul_zero];
       rw [ha.1 k₁ k₂ k hk₁, zero_mul, mul_zero]]
  · rw [solPerfectMem_def, spSelf_smul, map_mul,
      ha.2.1 (spSelf p k' (-k') k) ⟨p, hp, k', k, rfl⟩, zero_mul, mul_zero]
  · rw [solPerfectMem_def, spSelf_smul, map_mul]; rcases hp with rfl | rfl <;>
      [rw [hb.2.2 .a (by simp) m k' k (Or.inl rfl), mul_zero, mul_zero];
       rw [ha.2.2 .b (by simp) m k' k (Or.inl rfl), zero_mul, mul_zero]]
theorem solPerfectMem_spectralLoss_eq_zero (d : ℕ) [NeZero d] {scaleM : ℂ}
    (hscaleM : scaleM ^ 3 = ((d : ℂ) ^ 2)⁻¹) :
    spectralLoss (solPerfectMem d scaleM) = 0 ∧ spectralLossReal (solPerfectMem d scaleM) = 0 :=
  let hc := solPerfectMem_satisfiesSufficientGlobalCond d hscaleM
  ⟨spectralLoss_eq_zero_of_sufficient hc, spectralLossReal_eq_zero_of_sufficient hc⟩

/-- Canonical real-scaled perfect memorization global solution $\mathbf{z}_M$. -/
noncomputable def solPerfectMemReal (d : ℕ) [NeZero d] : WeightSpace (ZMod d) :=
  solPerfectMem d (realInvCubeRoot ((d : ℝ) ^ 2))
theorem solPerfectMemReal_def (d : ℕ) [NeZero d] :
    solPerfectMemReal d = solPerfectMem d (realInvCubeRoot ((d : ℝ) ^ 2)) := by rfl
@[simp] theorem solPerfectMemReal_ord (d : ℕ) [NeZero d] :
    (solPerfectMemReal d).ord = d ^ 2 := solPerfectMem_ord d _
theorem solPerfectMemReal_isHermitian (d : ℕ) [NeZero d] : (solPerfectMemReal d).IsHermitian :=
  WeightSpace.IsHermitian.smul_of_star_eq (star_realInvCubeRoot _)
    ((solZAlpha_isHermitian d).mul (solZBeta_isHermitian d))
theorem solPerfectMemReal_isZeroDC (d : ℕ) [NeZero d] : (solPerfectMemReal d).IsZeroDC :=
  WeightSpace.IsZeroDC.smul _ ((solZAlpha_isZeroDC d).mul (solZBeta_isZeroDC d))
theorem solPerfectMemReal_satisfiesSufficientGlobalCond (d : ℕ) [NeZero d] :
    SatisfiesSufficientGlobalCond (solPerfectMemReal d) :=
  solPerfectMem_satisfiesSufficientGlobalCond d (by
    simpa using realInvCubeRoot_cubed
      (pow_pos (Nat.cast_pos.mpr (NeZero.pos d)) 2 : (0 : ℝ) < (d : ℝ) ^ 2))
theorem solPerfectMemReal_spatialLoss_eq_zero (d : ℕ) [NeZero d] :
    spatialLoss (ZMod.stdAddCharEquiv d) (solPerfectMemReal d) = 0 :=
  spatialLoss_eq_zero_of_sufficient (ZMod.stdAddCharEquiv d)
    (solPerfectMemReal_isHermitian d) (solPerfectMemReal_isZeroDC d)
    (solPerfectMemReal_satisfiesSufficientGlobalCond d)

private theorem sum_erase_zero_stdAddChar_sub {d : ℕ} [NeZero d] (g₀ g : ZMod d) :
    (∑ k ∈ Finset.univ.erase (0 : ZMod d), ZMod.stdAddChar (k * (g - g₀))) =
      (d : ℂ) * zeroMeanProj (spatialOneHot g₀) g := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hfull : (∑ k : ZMod d, ZMod.stdAddChar (k * (g - g₀))) = if g = g₀ then (d : ℂ) else 0 := by
    rw [AddChar.sum_mulShift (g - g₀) (ZMod.isPrimitive_stdAddChar d)]
    split_ifs <;> simp_all [sub_eq_zero, ZMod.card]
  have herase : (∑ k ∈ Finset.univ.erase (0 : ZMod d), ZMod.stdAddChar (k * (g - g₀))) =
        (if g = g₀ then (d : ℂ) else 0) - 1 := by
    rw [← hfull, ← Finset.add_sum_erase Finset.univ (fun k => ZMod.stdAddChar (k * (g - g₀)))
      (Finset.mem_univ 0)]; simp
  rw [herase, zeroMeanProj_apply, sum_spatialOneHot, spatialOneHot_apply, ZMod.card, mul_one]
  by_cases hgg : g = g₀ <;> simp [hgg, mul_sub, mul_inv_cancel₀ hd0]

theorem rawPerfectMem_spatialWeights {d : ℕ} [NeZero d] (scaleM : ℂ) (j₁ j₂ : Fin d)
    (g : ZMod d) :
    let j := finProdFinEquiv (j₁, j₂)
    let a₁ : ZMod d := -(j₁.val : ZMod d)
    let a₂ : ZMod d := -(j₂.val : ZMod d)
    spatialWeightA (ZMod.stdAddCharEquiv d) (rawPerfectMem d scaleM) j g =
      scaleM * (d : ℂ) * zeroMeanProj (spatialOneHot a₁) g ∧
    spatialWeightB (ZMod.stdAddCharEquiv d) (rawPerfectMem d scaleM) j g =
      scaleM * (d : ℂ) * zeroMeanProj (spatialOneHot a₂) g ∧
    spatialWeightC (ZMod.stdAddCharEquiv d) (rawPerfectMem d scaleM) j g =
      scaleM * (d : ℂ) * zeroMeanProj (spatialOneHot (a₁ + a₂)) g := by
  dsimp only
  have hterm : ∀ {f : ZMod d → ℂ} (a₀ : ZMod d),
      (∀ k : ZMod d, k ≠ 0 → f k = scaleM * ZMod.stdAddChar (k * (g - a₀))) →
      (∑ k ∈ Finset.univ.erase (0 : ZMod d), f k) =
        scaleM * (d : ℂ) * zeroMeanProj (spatialOneHot a₀) g := fun a₀ hf => by
    rw [Finset.sum_congr rfl fun k hk => hf k (Finset.mem_erase.mp hk).1, ← Finset.mul_sum,
      sum_erase_zero_stdAddChar_sub, mul_assoc]
  refine ⟨hterm _ fun k hk => ?_, hterm _ fun k hk => ?_, ?_⟩
  · rw [(rawPerfectMem_apply scaleM hk j₁ j₂).1, ZMod.stdAddCharEquiv_apply,
      ZMod.stdAddCharHom_apply, mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
  · rw [(rawPerfectMem_apply scaleM hk j₁ j₂).2.1, ZMod.stdAddCharEquiv_apply,
      ZMod.stdAddCharHom_apply, mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
  · change (∑ k ∈ Finset.univ.erase (0 : ZMod d),
        rawPerfectMem d scaleM .c k (finProdFinEquiv (j₁, j₂)) *
          star (ZMod.stdAddCharEquiv d k g)) = _
    have hneg : (∑ k ∈ Finset.univ.erase (0 : ZMod d),
          rawPerfectMem d scaleM .c k (finProdFinEquiv (j₁, j₂)) *
            star (ZMod.stdAddCharEquiv d k g)) =
        ∑ k ∈ Finset.univ.erase (0 : ZMod d),
          scaleM * ZMod.stdAddChar (k * (g - (-(j₁.val : ZMod d) + -(j₂.val : ZMod d)))) := by
      refine Finset.sum_equiv (Equiv.neg (ZMod d))
        (fun k => by simp [Finset.mem_erase, neg_eq_zero]) fun k hk => ?_
      rw [(rawPerfectMem_apply scaleM (Finset.mem_erase.mp hk).1 j₁ j₂).2.2,
        ZMod.stdAddCharEquiv_apply, ZMod.stdAddCharHom_apply, ← stdAddChar_neg_eq_star, mul_assoc,
        ← AddChar.map_add_eq_mul]
      exact congrArg (scaleM * ZMod.stdAddChar ·) (by dsimp [Equiv.neg]; ring)
    rw [hneg, ← Finset.mul_sum, sum_erase_zero_stdAddChar_sub, mul_assoc]

/-! ### Order-4 Single-Frequency Partial Solutions -/

/-- Order-$1$ generator $\mathbf{u}_\xi^{(k)}$ with $[\xi, -i \bar{\xi}, i]$ at $+k$. -/
def genUXi {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ξ : ℂ) : WeightSpace K :=
  singleFreqGen k ξ (-Complex.I * star ξ) Complex.I
theorem genUXi_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ξ : ℂ) :
    genUXi k ξ = singleFreqGen k ξ (-Complex.I * star ξ) Complex.I := by rfl
/-- Order-$2$ single-frequency weight $\mathbf{z}_\xi^{(k)} = \mathbf{1}_k +
$\mathbf{u}_\xi^{(k)}$. -/
def solZXi {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ξ : ℂ) : WeightSpace K :=
  genOne k + genUXi k ξ
theorem solZXi_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ξ : ℂ) :
    solZXi k ξ = genOne k + genUXi k ξ := by rfl
/-- Order-$4$ single-frequency partial solution $\mathbf{z}_{F4}^{(k)}$. -/
def solF4 {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ξ : ℂ) : WeightSpace K :=
  solZNu k Complex.I * solZXi k ξ
theorem solF4_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ξ : ℂ) :
    solF4 k ξ = solZNu k Complex.I * solZXi k ξ := by rfl
@[simp] theorem solZXi_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ξ : ℂ) :
    (solZXi k ξ).ord = 2 := by simp [solZXi_def, genUXi_def]
@[simp] theorem solF4_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ξ : ℂ) :
    (solF4 k ξ).ord = 4 := by simp [solF4_def]
theorem solZXi_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k)
    (ξ : ℂ) : (solZXi k ξ).IsHermitian :=
  (genOne_isHermitian hk).add (singleFreqGen_isHermitian hk _ _ _)
theorem solZXi_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0)
    (ξ : ℂ) : (solZXi k ξ).IsZeroDC :=
  (genOne_isZeroDC hk0).add (singleFreqGen_isZeroDC hk0 _ _ _)
theorem solF4_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k)
    (ξ : ℂ) : (solF4 k ξ).IsHermitian :=
  (solZNu_isHermitian hk Complex.I).mul (solZXi_isHermitian hk ξ)
theorem solF4_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0)
    (ξ : ℂ) : (solF4 k ξ).IsZeroDC :=
  (solZNu_isZeroDC hk0 Complex.I).mul_left (solZXi k ξ)

@[elab_as_elim] private theorem freq_cases {K : Type*} [AddCommGroup K] (k : K)
    {motive : K → Prop} (pos : motive k) (neg : motive (-k))
    (other : ∀ x, x ≠ k → x ≠ -k → motive x) (k' : K) : motive k' := by
  classical
  exact if h1 : k' = k then h1 ▸ pos else if h2 : k' = -k then h2 ▸ neg else other k' h1 h2

private theorem sfFactor_mul_sub_eq_zero {K : Type*} [AddCommGroup K] [DecidableEq K] {k m k' : K}
    (hm : m ≠ 0) (hsame : m - k' ≠ k') (a b : ℂ) :
    sfFactor k k' a * sfFactor k (m - k') b = 0 := by
  have hsub : ∀ x : K, m - x ≠ -x := fun x h => hm (by rw [← add_sub_cancel x m, h, add_neg_cancel])
  induction k' using freq_cases k with
  | pos => rw [sfFactor_of_ne hsame (hsub k), mul_zero]
  | neg => rw [sfFactor_of_ne (by simpa using hsub (-k)) hsame, mul_zero]
  | other x hx1 hx2 => rw [sfFactor_of_ne hx1 hx2, zero_mul]

private theorem solF4_spCross_eval {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K}
    (hk : k ≠ -k) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (k₁ k₂ k₃ : K) :
    spCross k₁ k₂ k₃ (solF4 k ξ) =
      if (k₁ = k ∧ k₂ = k ∧ k₃ = k) ∨ (k₁ = -k ∧ k₂ = -k ∧ k₃ = -k) then 4 else 0 := by
  have hnk : -k ≠ k := Ne.symm hk; have hξ_mul : ξ * star ξ = 1 := norm_one_mul_star hξ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hstarI : star Complex.I = -Complex.I := Complex.conj_I
  rw [solF4_def, map_mul, solZNu_I_eq, genU4c_def, solZXi_def, genOne_def, genUXi_def,
    map_add, map_add, spCross_singleFreqGen, spCross_singleFreqGen, spCross_singleFreqGen]
  refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k₁ <;>
    refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k₂ <;>
    refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k₃ <;>
    simp only [sfFactor_self, sfFactor_neg hk, star_one, star_mul, star_neg, star_star, hstarI,
      hk, hnk, and_self, true_or, or_true, false_and, and_false, or_self, ↓reduceIte]
  · linear_combination (-1 + Complex.I ^ 2 * ξ * star ξ - 2 * ξ * star ξ) * hI2 + 2 * hξ_mul
  · linear_combination (-1 + 2 * ξ * star ξ - Complex.I ^ 2 * ξ * star ξ) * hI2 - 2 * hξ_mul
  · linear_combination (1 + Complex.I ^ 2 * ξ ^ 2) * hI2
  · linear_combination (1 - Complex.I ^ 2 * ξ ^ 2) * hI2
  · linear_combination (1 - Complex.I ^ 2 * star ξ ^ 2) * hI2
  · linear_combination (1 + Complex.I ^ 2 * star ξ ^ 2) * hI2
  · linear_combination (-1 + 2 * star ξ * ξ - Complex.I ^ 2 * star ξ * ξ) * hI2 - 2 * hξ_mul
  · linear_combination (-1 + Complex.I ^ 2 * star ξ * ξ - 2 * star ξ * ξ) * hI2 + 2 * hξ_mul

private theorem solZNu_I_spSelf_same {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K}
    (hk : k ≠ -k) {p : ParamIndex} (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex))
    (k₁ k₃ : K) : spSelf p k₁ k₁ k₃ (solZNu k Complex.I) = 0 := by
  have hstarI : star Complex.I = -Complex.I := Complex.conj_I
  rw [solZNu_I_eq, genU4c_def, genOne_def, map_add, spSelf_singleFreqGen, spSelf_singleFreqGen]
  refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2]) k₁ <;>
    refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2]) k₃ <;>
    rcases hp with rfl | rfl <;>
    · simp only [sfFactor_self, sfFactor_neg hk, paramTriple_a, paramTriple_b, star_one, star_neg,
        hstarI]; linear_combination Complex.I_sq

theorem solF4_hasZeroSet_rc_rstar {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K}
    (hk : k ≠ -k) {ξ : ℂ} (hξ : ‖ξ‖ = 1) : HasZeroSet (solF4 k ξ) (setRc K ∪ setRstar K) := by
  rintro r (⟨k₁, k₂, k₃, hne, rfl⟩ | ⟨p, hp, m, k', k₃, hm, rfl⟩)
  · rw [solF4_spCross_eval hk hξ, ite_eq_right_iff]
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> exact False.elim (hne ⟨rfl, rfl⟩)
  · rw [solF4_def, map_mul]
    have hnu0 : spSelf p k' (m - k') k₃ (solZNu k Complex.I) = 0 := by
      by_cases hsame : m - k' = k'
      · rw [hsame]; exact solZNu_I_spSelf_same hk hp k' k₃
      · rw [solZNu_I_eq, genU4c_def, genOne_def, map_add, spSelf_singleFreqGen,
          spSelf_singleFreqGen, sfFactor_mul_sub_eq_zero hm hsame,
          sfFactor_mul_sub_eq_zero hm hsame]; ring
    rw [hnu0, zero_mul]

theorem solF4_spCross_self {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (k' : K) :
    spCross k' k' k' (solF4 k ξ) = if k' = k ∨ k' = -k then 4 else 0 := by
  rw [solF4_spCross_eval hk hξ]; by_cases h : k' = k ∨ k' = -k
  · rcases h with rfl | rfl <;> simp [hk, Ne.symm hk]
  · push Not at h; simp [h.1, h.2]

theorem solF4_spSelf_rn {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {p : ParamIndex}
    (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) (k' k₃ : K) :
    spSelf p k' (-k') k₃ (solF4 k ξ) =
      if k' = k ∨ k' = -k then
        if k₃ = k then 2 * (1 + Complex.I) else if k₃ = -k then 2 * (1 - Complex.I) else 0
      else 0 := by
  have hnk : -k ≠ k := Ne.symm hk; have hξ_mul : ξ * star ξ = 1 := norm_one_mul_star hξ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hstarI : star Complex.I = -Complex.I := Complex.conj_I
  rw [solF4_def, map_mul, solZNu_I_eq, genU4c_def, solZXi_def, genOne_def, genUXi_def,
    map_add, map_add, spSelf_singleFreqGen, spSelf_singleFreqGen, spSelf_singleFreqGen]
  refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k' <;>
    refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k₃ <;>
    rcases hp with rfl | rfl <;>
    (simp only [neg_neg, sfFactor_self, sfFactor_neg hk, paramTriple_a, paramTriple_b,
      star_one, star_mul, star_neg, star_star, hstarI, hk, hnk, true_or, or_true, ↓reduceIte]
     first
     | linear_combination (-1 - Complex.I * ξ * star ξ) * hI2 + 2 * Complex.I * hξ_mul
     | linear_combination (-1 - 2 * Complex.I * ξ * star ξ + Complex.I ^ 3 * ξ * star ξ) * hI2 +
         2 * Complex.I * hξ_mul
     | linear_combination (-1 + Complex.I * ξ * star ξ) * hI2 - 2 * Complex.I * hξ_mul
     | linear_combination (-1 + 2 * Complex.I * ξ * star ξ - Complex.I ^ 3 * ξ * star ξ) * hI2 -
         2 * Complex.I * hξ_mul)

theorem solF4_spSelf_rn_ne_zero {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    spSelf .a k (-k) k (solF4 k ξ) = 2 * (1 + Complex.I) ∧
      spSelf .b k (-k) k (solF4 k ξ) = 2 * (1 + Complex.I) ∧ ¬HasZeroSet (solF4 k ξ) (setRn K) := by
  have ha := solF4_spSelf_rn hk hξ (p := .a) (by simp) k k
  have hb := solF4_spSelf_rn hk hξ (p := .b) (by simp) k k
  simp only [true_or, ↓reduceIte] at ha hb; refine ⟨ha, hb, fun hzero => ?_⟩
  have h0 : spSelf .a k (-k) k (solF4 k ξ) = 0 :=
    hzero (spSelf .a k (-k) k) ⟨.a, by simp, k, k, rfl⟩
  rw [ha] at h0; have hre := congr_arg Complex.re h0; norm_num at hre

/-! ### Mixed Order-4/6 Global Solutions and Cross-Frequency Cancellation -/

/-- General sufficient condition for zero spectral loss via cross-frequency cancellation
$\sum_{k'} r_{p, k', -k', k}(\mathbf{z}) = 0$ on $R_{\mathrm{n}}$. -/
theorem spectralLoss_eq_zero_of_sum_rn_zero {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} (hg : HasOneSet z (setRg K))
    (hrc_star : HasZeroSet z (setRc K ∪ setRstar K))
    (hrn_sum : ∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
      ∀ k : K, k ≠ 0 → ∑ k' : K, spSelf p k' (-k') k z = 0) :
    spectralLoss z = 0 ∧ spectralLossReal z = 0 := by
  have hAt : ∀ k : K, k ≠ 0 → spectralLossAt z k = -1 := fun k hk => by
    have hdiag : spCross k k k z = 1 := hg (spCross k k k) ⟨k, hk, rfl⟩
    have hcross : (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2) = 1 := by
      rw [Finset.sum_eq_single k (fun k₁ _ h1 => Finset.sum_eq_zero fun k₂ _ => by
          simp [hrc_star (spCross k₁ k₂ k) (Or.inl ⟨k₁, k₂, k, fun h => h1 (h.1.trans h.2), rfl⟩)])
        (fun h => False.elim (h (Finset.mem_univ k))),
        Finset.sum_eq_single k (fun k₂ _ h2 => by
          simp [hrc_star (spCross k k₂ k) (Or.inl ⟨k, k₂, k, fun h => h2 h.2, rfl⟩)])
        (fun h => False.elim (h (Finset.mem_univ k)))]; simp [hdiag]
    have hrn : ∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z) = 0 := by
      rw [Finset.sum_add_distrib, hrn_sum .a (by simp) k hk, hrn_sum .b (by simp) k hk, add_zero]
    have hstar : ∑ m ∈ Finset.univ.erase (0 : K),
          ((‖∑ k' : K, spSelf .a k' (m - k') k z‖ : ℂ) ^ 2 +
            (‖∑ k' : K, spSelf .b k' (m - k') k z‖ : ℂ) ^ 2) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        have hm0 := (Finset.mem_erase.mp hm).1
        have ha : ∀ k', spSelf .a k' (m - k') k z = 0 :=
          fun k' => hrc_star (spSelf .a k' (m - k') k) (Or.inr ⟨.a, by simp, m, k', k, hm0, rfl⟩)
        have hb : ∀ k', spSelf .b k' (m - k') k z = 0 :=
          fun k' => hrc_star (spSelf .b k' (m - k') k) (Or.inr ⟨.b, by simp, m, k', k, hm0, rfl⟩)
        simp [ha, hb]
    rw [spectralLossAt_def, hdiag, hcross, hrn, hstar]; simp; ring
  have hloss : spectralLoss z = 0 := by
    have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
    have hd : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [spectralLoss_def, Finset.sum_congr rfl fun k hk => hAt k (Finset.mem_erase.mp hk).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]; field_simp [hd]; ring
  exact ⟨hloss, by rw [spectralLossReal_def, hloss, Complex.zero_re]⟩

/-- Off-frequency bank-$c$ bias factor equal to $\gamma$ on $\mathrm{halfFreqs}(d) \setminus
\{k_0\}$ and $\bar{\gamma}$ on its negatives. -/
def pertTail {d : ℕ} (k₀ m : ZMod d) (γ : ℂ) : ℂ :=
  if m ∈ (halfFreqs d).erase k₀ then γ else if -m ∈ (halfFreqs d).erase k₀ then star γ else 0
theorem pertTail_def {d : ℕ} (k₀ m : ZMod d) (γ : ℂ) : pertTail k₀ m γ =
    if m ∈ (halfFreqs d).erase k₀ then γ
    else if -m ∈ (halfFreqs d).erase k₀ then star γ else 0 := by rfl
/-- Perturbed bank-$c$ factor equal to $c_0$ at $+k_0$, $\bar{c}_0$ at $-k_0$, and `pertTail`
elsewhere. -/
def pertCFactor {d : ℕ} (k₀ m : ZMod d) (c₀ γ : ℂ) : ℂ :=
  if m = k₀ then c₀ else if m = -k₀ then star c₀ else pertTail k₀ m γ
theorem pertCFactor_def {d : ℕ} (k₀ m : ZMod d) (c₀ γ : ℂ) : pertCFactor k₀ m c₀ γ =
    if m = k₀ then c₀ else if m = -k₀ then star c₀ else pertTail k₀ m γ := by rfl
theorem pertCFactor_of_mem_pair {d : ℕ} {k₀ m : ZMod d} (hm : m = k₀ ∨ m = -k₀) (c₀ γ : ℂ) :
    pertCFactor k₀ m c₀ γ = sfFactor k₀ m c₀ := by
  rw [pertCFactor_def, sfFactor_def]
  rcases hm with rfl | rfl <;> [simp; by_cases h : -k₀ = k₀ <;> simp [h]]
theorem pertCFactor_of_not_mem_pair {d : ℕ} {k₀ m : ZMod d} (hm1 : m ≠ k₀) (hm2 : m ≠ -k₀)
    (c₀ γ : ℂ) : pertCFactor k₀ m c₀ γ = pertTail k₀ m γ := by simp [pertCFactor_def, hm1, hm2]
private theorem pertTail_neg {d : ℕ} [NeZero d] (k₀ m : ZMod d) (γ : ℂ) :
    pertTail k₀ (-m) γ = star (pertTail k₀ m γ) := by
  rw [pertTail_def, pertTail_def, neg_neg]; by_cases hm1 : m ∈ (halfFreqs d).erase k₀
  · have hnot : -m ∉ (halfFreqs d).erase k₀ := fun h =>
      halfFreqs_not_mem_neg (Finset.mem_of_mem_erase hm1) (Finset.mem_of_mem_erase h)
    simp only [hm1, hnot, ↓reduceIte]
  · by_cases hm2 : -m ∈ (halfFreqs d).erase k₀ <;> simp [hm1, hm2]
private theorem pertTail_zero {d : ℕ} [NeZero d] (k₀ : ZMod d) (γ : ℂ) : pertTail k₀ 0 γ = 0 := by
  have hnot : (0 : ZMod d) ∉ (halfFreqs d).erase k₀ :=
    fun h => halfFreqs_ne_zero (Finset.mem_of_mem_erase h) rfl
  simp only [pertTail_def, neg_zero, hnot, ↓reduceIte]

/-- Raw order-$1$ tensor supported at $\pm k_0$ with off-frequency bank-$c$ bias $\gamma$. -/
def pertSingleFreqRaw {d : ℕ} (k₀ : ZMod d) (a b c₀ γ : ℂ) : RawWeight (ZMod d) 1
  | .a, k', _ => sfFactor k₀ k' a | .b, k', _ => sfFactor k₀ k' b
  | .c, k', _ => pertCFactor k₀ k' c₀ γ
/-- Order-$1$ weight in $\mathcal{Z}$ corresponding to `pertSingleFreqRaw k₀ a b c₀ γ`. -/
def pertSingleFreqGen {d : ℕ} (k₀ : ZMod d) (a b c₀ γ : ℂ) : WeightSpace (ZMod d) :=
  WeightSpace.ofRaw (pertSingleFreqRaw k₀ a b c₀ γ)
theorem pertSingleFreqGen_def {d : ℕ} (k₀ : ZMod d) (a b c₀ γ : ℂ) :
    pertSingleFreqGen k₀ a b c₀ γ = WeightSpace.ofRaw (pertSingleFreqRaw k₀ a b c₀ γ) := by rfl
@[simp] theorem pertSingleFreqGen_ord {d : ℕ} (k₀ : ZMod d) (a b c₀ γ : ℂ) :
    (pertSingleFreqGen k₀ a b c₀ γ).ord = 1 := by rfl

private theorem pertSingleFreqGen_isHermitian {d : ℕ} [NeZero d] {k₀ : ZMod d}
    (hk₀ : k₀ ∈ halfFreqs d) (a b c₀ γ : ℂ) : (pertSingleFreqGen k₀ a b c₀ γ).IsHermitian := by
  have hk0_neg := halfFreqs_ne_neg hk₀; have hnk0 := Ne.symm hk0_neg
  rw [pertSingleFreqGen_def, WeightSpace.isHermitian_ofRaw, RawWeight.isHermitian_iff]
  rintro (_ | _ | _) k' j
  · exact sfFactor_neg_freq hk0_neg k' a
  · exact sfFactor_neg_freq hk0_neg k' b
  · change pertCFactor k₀ (-k') c₀ γ = star (pertCFactor k₀ k' c₀ γ)
    by_cases h1 : k' = k₀
    · rw [h1, pertCFactor_def, pertCFactor_def]; simp [hnk0]
    · by_cases h2 : k' = -k₀
      · rw [h2, neg_neg, pertCFactor_def, pertCFactor_def]; simp [hnk0]
      · rw [pertCFactor_of_not_mem_pair (fun h => h2 (by rw [← h, neg_neg]))
          (fun h => h1 (neg_inj.mp h)), pertCFactor_of_not_mem_pair h1 h2, pertTail_neg]
private theorem pertSingleFreqGen_isZeroDC {d : ℕ} [NeZero d] {k₀ : ZMod d}
    (hk₀ : k₀ ∈ halfFreqs d) (a b c₀ γ : ℂ) : (pertSingleFreqGen k₀ a b c₀ γ).IsZeroDC := by
  have h01 : (0 : ZMod d) ≠ k₀ := Ne.symm (halfFreqs_ne_zero hk₀)
  have h02 : (0 : ZMod d) ≠ -k₀ := fun h => halfFreqs_ne_zero hk₀ (neg_eq_zero.mp h.symm)
  rw [pertSingleFreqGen_def, WeightSpace.isZeroDC_ofRaw, RawWeight.isZeroDC_iff]
  rintro (_ | _ | _) j
  · exact sfFactor_of_ne h01 h02 a
  · exact sfFactor_of_ne h01 h02 b
  · change pertCFactor k₀ 0 c₀ γ = 0; rw [pertCFactor_of_not_mem_pair h01 h02, pertTail_zero]

theorem spCross_pertSingleFreqGen {d : ℕ} (k₁ k₂ m k₀ : ZMod d) (a b c₀ γ : ℂ) :
    spCross k₁ k₂ m (pertSingleFreqGen k₀ a b c₀ γ) =
      sfFactor k₀ k₁ a * sfFactor k₀ k₂ b * pertCFactor k₀ m c₀ γ := by
  simp [pertSingleFreqGen_def, pertSingleFreqRaw]
theorem spSelf_a_pertSingleFreqGen {d : ℕ} (k₁ k₂ m k₀ : ZMod d) (a b c₀ γ : ℂ) :
    spSelf .a k₁ k₂ m (pertSingleFreqGen k₀ a b c₀ γ) =
      sfFactor k₀ k₁ a * sfFactor k₀ k₂ a * pertCFactor k₀ m c₀ γ := by
  simp [pertSingleFreqGen_def, pertSingleFreqRaw]
theorem spSelf_b_pertSingleFreqGen {d : ℕ} (k₁ k₂ m k₀ : ZMod d) (a b c₀ γ : ℂ) :
    spSelf .b k₁ k₂ m (pertSingleFreqGen k₀ a b c₀ γ) =
      sfFactor k₀ k₁ b * sfFactor k₀ k₂ b * pertCFactor k₀ m c₀ γ := by
  simp [pertSingleFreqGen_def, pertSingleFreqRaw]
private theorem spSelf_ab_eq_pertSingleFreqGen {d : ℕ} {p : ParamIndex}
    (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) (k₁ k₂ m k₀ : ZMod d) (a c₀ γ : ℂ) :
    spSelf p k₁ k₂ m (pertSingleFreqGen k₀ a a c₀ γ) =
      sfFactor k₀ k₁ a * sfFactor k₀ k₂ a * pertCFactor k₀ m c₀ γ := by
  rcases hp with rfl | rfl <;> simp [pertSingleFreqGen_def, pertSingleFreqRaw]

/-- Perturbed order-$3$ weight $\hat{\mathbf{z}}_{\mathrm{syn}}^{(k_0)}$. -/
noncomputable def solZSynPerturbed {d : ℕ} (k₀ : ZMod d) : WeightSpace (ZMod d) :=
  pertSingleFreqGen k₀ (star omega3) (star omega3) (star omega3) 1 +
    pertSingleFreqGen k₀ omega3 omega3 omega3 1 + pertSingleFreqGen k₀ 1 1 1 1
theorem solZSynPerturbed_def {d : ℕ} (k₀ : ZMod d) : solZSynPerturbed k₀ =
    pertSingleFreqGen k₀ (star omega3) (star omega3) (star omega3) 1 +
      pertSingleFreqGen k₀ omega3 omega3 omega3 1 + pertSingleFreqGen k₀ 1 1 1 1 := by rfl
/-- Perturbed order-$2$ weight $\hat{\mathbf{z}}_{\nu = 1}^{(k_0)}(\gamma)$. -/
def solZNuOnePerturbed {d : ℕ} (k₀ : ZMod d) (γ : ℂ) : WeightSpace (ZMod d) :=
  pertSingleFreqGen k₀ 1 (-1) (-1) γ + pertSingleFreqGen k₀ 1 1 1 γ
theorem solZNuOnePerturbed_def {d : ℕ} (k₀ : ZMod d) (γ : ℂ) : solZNuOnePerturbed k₀ γ =
    pertSingleFreqGen k₀ 1 (-1) (-1) γ + pertSingleFreqGen k₀ 1 1 1 γ := by rfl
/-- Perturbed order-$6$ weight $\hat{\mathbf{z}}_{F6}^{(k_0)}(\gamma)$ with bias $\gamma$. -/
noncomputable def solF6PerturbedWith {d : ℕ} (k₀ : ZMod d) (γ : ℂ) : WeightSpace (ZMod d) :=
  solZSynPerturbed k₀ * solZNuOnePerturbed k₀ γ
theorem solF6PerturbedWith_def {d : ℕ} (k₀ : ZMod d) (γ : ℂ) :
    solF6PerturbedWith k₀ γ = solZSynPerturbed k₀ * solZNuOnePerturbed k₀ γ := by rfl
/-- Perturbed order-$6$ weight $\hat{\mathbf{z}}_{F6}^{(k_0)}$ with bias $\gamma = -(1 + i)/2$. -/
noncomputable def solF6Perturbed {d : ℕ} (k₀ : ZMod d) : WeightSpace (ZMod d) :=
  solF6PerturbedWith k₀ (-(1 + Complex.I) / 2)
theorem solF6Perturbed_def {d : ℕ} (k₀ : ZMod d) :
    solF6Perturbed k₀ = solF6PerturbedWith k₀ (-(1 + Complex.I) / 2) := by rfl
/-- Mixed order-$4/6$ global solution $\mathbf{z}_{F4/6}$. -/
noncomputable def solF46 {d : ℕ} (k₀ : ZMod d) (ξ : ℂ) (scale6 scale4 : ℂ) :
    WeightSpace (ZMod d) :=
  scale6 • solF6Perturbed k₀ + scale4 • ∑ k ∈ (halfFreqs d).erase k₀, solF4 k ξ
theorem solF46_def {d : ℕ} (k₀ : ZMod d) (ξ : ℂ) (scale6 scale4 : ℂ) :
    solF46 k₀ ξ scale6 scale4 =
      scale6 • solF6Perturbed k₀ + scale4 • ∑ k ∈ (halfFreqs d).erase k₀, solF4 k ξ := by rfl

@[simp] theorem solF6PerturbedWith_ord {d : ℕ} (k₀ : ZMod d) (γ : ℂ) :
    (solF6PerturbedWith k₀ γ).ord = 6 := by
  simp [solF6PerturbedWith_def, solZSynPerturbed_def, solZNuOnePerturbed_def]
@[simp] theorem solF6Perturbed_ord {d : ℕ} (k₀ : ZMod d) : (solF6Perturbed k₀).ord = 6 :=
  solF6PerturbedWith_ord k₀ _
theorem solF6PerturbedWith_isHermitian {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d)
    (γ : ℂ) : (solF6PerturbedWith k₀ γ).IsHermitian :=
  (((pertSingleFreqGen_isHermitian hk₀ _ _ _ _).add
    (pertSingleFreqGen_isHermitian hk₀ _ _ _ _)).add
    (pertSingleFreqGen_isHermitian hk₀ _ _ _ _)).mul
    ((pertSingleFreqGen_isHermitian hk₀ _ _ _ _).add (pertSingleFreqGen_isHermitian hk₀ _ _ _ _))
theorem solF6PerturbedWith_isZeroDC {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d)
    (γ : ℂ) : (solF6PerturbedWith k₀ γ).IsZeroDC :=
  (((pertSingleFreqGen_isZeroDC hk₀ _ _ _ _).add
    (pertSingleFreqGen_isZeroDC hk₀ _ _ _ _)).add
    (pertSingleFreqGen_isZeroDC hk₀ _ _ _ _)).mul_left _
theorem solF6Perturbed_isHermitian {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d) :
    (solF6Perturbed k₀).IsHermitian := solF6PerturbedWith_isHermitian hk₀ _
theorem solF6Perturbed_isZeroDC {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d) :
    (solF6Perturbed k₀).IsZeroDC := solF6PerturbedWith_isZeroDC hk₀ _
theorem solF46_ord {d : ℕ} [NeZero d] (hd : Odd d) {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d) (ξ : ℂ)
    (scale6 scale4 : ℂ) :
    (solF46 k₀ ξ scale6 scale4).ord = 2 * d ∧
      (5 ≤ d → (solF46 k₀ ξ scale6 scale4).ord < 3 * (d - 1)) := by
  have h1 : 1 ≤ (d - 1) / 2 :=
    ((mem_halfFreqs_iff k₀).mp hk₀).1.trans ((mem_halfFreqs_iff k₀).mp hk₀).2
  have hord : (solF46 k₀ ξ scale6 scale4).ord = 2 * d := by
    have hsum : (∑ k ∈ (halfFreqs d).erase k₀, ordHom (ZMod d) (solF4 k ξ)) =
        ∑ _k ∈ (halfFreqs d).erase k₀, 4 := Finset.sum_congr rfl fun _ _ => by simp
    rw [solF46_def, WeightSpace.ord_add, WeightSpace.ord_smul, WeightSpace.ord_smul,
      solF6Perturbed_ord, ← ordHom_apply, map_sum, hsum, Finset.sum_const,
      Finset.card_erase_of_mem hk₀, halfFreqs_card, smul_eq_mul]
    rcases hd with ⟨m, rfl⟩; omega
  exact ⟨hord, fun _ => by rw [hord]; omega⟩

private theorem sfFactor_neg_one_add_one {K : Type*} [Neg K] [DecidableEq K] (k k' : K) :
    sfFactor k k' (-1) + sfFactor k k' 1 = 0 := by
  rw [sfFactor_def, sfFactor_def]; split_ifs <;> simp
private theorem sfFactor_omega3_sq_eq {K : Type*} [Neg K] [DecidableEq K] (k k' : K) :
    (sfFactor k k' omega3) ^ 2 = sfFactor k k' (star omega3) := by
  rw [sfFactor_def, sfFactor_def]
  split_ifs <;> [rw [star_omega3]; rw [star_omega3, star_pow, star_omega3]; simp]
private theorem sfFactor_omega3_sum_sq_eq_zero {K : Type*} [Neg K] [DecidableEq K] (k k' : K) :
    (sfFactor k k' (star omega3)) ^ 2 + (sfFactor k k' omega3) ^ 2 + (sfFactor k k' 1) ^ 2 = 0 := by
  rw [sfFactor_def, sfFactor_def, sfFactor_def]; split_ifs
  · rw [star_omega3_sq, ← star_omega3]; linear_combination one_add_omega3_add_star_omega3
  · rw [star_star, star_omega3_sq, star_one, ← star_omega3]
    linear_combination one_add_omega3_add_star_omega3
  · ring

theorem spCross_solF6PerturbedWith {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d)
    (γ : ℂ) (k₁ k₂ m : ZMod d) :
    spCross k₁ k₂ m (solF6PerturbedWith k₀ γ) =
      if (k₁ = k₀ ∧ k₂ = k₀ ∧ m = k₀) ∨ (k₁ = -k₀ ∧ k₂ = -k₀ ∧ m = -k₀) then 6 else 0 := by
  rw [solF6PerturbedWith_def, map_mul]; have hk0_neg := halfFreqs_ne_neg hk₀
  by_cases hm : m = k₀ ∨ m = -k₀
  · have hsyn : spCross k₁ k₂ m (solZSynPerturbed k₀) = spCross k₁ k₂ m (solZSyn k₀) := by
      rw [solZSynPerturbed_def, solZSyn_def, genUSyn_def, genOne_def, map_add, map_add, map_add,
        map_add, map_pow, spCross_pertSingleFreqGen, spCross_pertSingleFreqGen,
        spCross_pertSingleFreqGen, spCross_singleFreqGen, spCross_singleFreqGen,
        pertCFactor_of_mem_pair hm, pertCFactor_of_mem_pair hm, pertCFactor_of_mem_pair hm,
        mul_pow, mul_pow, sfFactor_omega3_sq_eq, sfFactor_omega3_sq_eq, sfFactor_omega3_sq_eq]
    have hnu : spCross k₁ k₂ m (solZNuOnePerturbed k₀ γ) = spCross k₁ k₂ m (solZNu k₀ 1) := by
      rw [solZNuOnePerturbed_def, solZNu_def, genUNu_def, genOne_def, map_add, map_add,
        spCross_pertSingleFreqGen, spCross_pertSingleFreqGen, spCross_singleFreqGen,
        spCross_singleFreqGen, pertCFactor_of_mem_pair hm, pertCFactor_of_mem_pair hm]; simp
    rw [hsyn, hnu, ← map_mul]
    by_cases hdiag : (k₁ = k₀ ∧ k₂ = k₀ ∧ m = k₀) ∨ (k₁ = -k₀ ∧ k₂ = -k₀ ∧ m = -k₀)
    · rcases hdiag with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [spCross_diag_solZSyn_mul_solZNu hk0_neg (ν := 1) (by simp)]
    · have hne : ¬(k₁ = k₂ ∧ k₂ = m) := by
        rintro ⟨rfl, rfl⟩; rcases hm with rfl | rfl <;>
          [exact hdiag (Or.inl ⟨rfl, rfl, rfl⟩); exact hdiag (Or.inr ⟨rfl, rfl, rfl⟩)]
      rw [solZSyn_mul_solZNu_hasZeroSet hk0_neg (ν := 1) (by simp) (spCross k₁ k₂ m)
        (Or.inl (Or.inl ⟨k₁, k₂, m, hne, rfl⟩)), ite_eq_right_iff.mpr fun h => False.elim (hdiag h)]
  · push Not at hm
    have hnu0 : spCross k₁ k₂ m (solZNuOnePerturbed k₀ γ) = 0 := by
      rw [solZNuOnePerturbed_def, map_add, spCross_pertSingleFreqGen, spCross_pertSingleFreqGen,
        pertCFactor_of_not_mem_pair hm.1 hm.2, pertCFactor_of_not_mem_pair hm.1 hm.2]
      linear_combination sfFactor k₀ k₁ 1 * pertTail k₀ m γ * sfFactor_neg_one_add_one k₀ k₂
    have hnot : ¬((k₁ = k₀ ∧ k₂ = k₀ ∧ m = k₀) ∨ (k₁ = -k₀ ∧ k₂ = -k₀ ∧ m = -k₀)) := by
      rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> [exact hm.1 h; exact hm.2 h]
    rw [hnu0, mul_zero, ite_eq_right_iff.mpr fun h => False.elim (hnot h)]

private theorem spSelf_solZSynPerturbed_eq_solZSyn_of_mem_pair {d : ℕ} {k₀ k₃ : ZMod d}
    (hk₃ : k₃ = k₀ ∨ k₃ = -k₀) {p : ParamIndex}
    (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) (k₁ k₂ : ZMod d) :
    spSelf p k₁ k₂ k₃ (solZSynPerturbed k₀) = spSelf p k₁ k₂ k₃ (solZSyn k₀) := by
  rw [solZSynPerturbed_def, solZSyn_def, genUSyn_def, genOne_def, map_add, map_add, map_add,
    map_add, map_pow, spSelf_ab_eq_pertSingleFreqGen hp, spSelf_ab_eq_pertSingleFreqGen hp,
    spSelf_ab_eq_pertSingleFreqGen hp, spSelf_singleFreqGen, spSelf_singleFreqGen,
    pertCFactor_of_mem_pair hk₃, pertCFactor_of_mem_pair hk₃, pertCFactor_of_mem_pair hk₃]
  rcases hp with rfl | rfl <;> simp [mul_pow, sfFactor_omega3_sq_eq]

private theorem spSelf_solZSynPerturbed_of_not_mem_pair {d : ℕ} {k₀ k₃ : ZMod d}
    (hk₃1 : k₃ ≠ k₀) (hk₃2 : k₃ ≠ -k₀) {p : ParamIndex}
    (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) (k₁ k₂ : ZMod d) :
    spSelf p k₁ k₂ k₃ (solZSynPerturbed k₀) =
      (sfFactor k₀ k₁ (star omega3) * sfFactor k₀ k₂ (star omega3) +
        sfFactor k₀ k₁ omega3 * sfFactor k₀ k₂ omega3 +
        sfFactor k₀ k₁ 1 * sfFactor k₀ k₂ 1) * pertTail k₀ k₃ 1 := by
  rw [solZSynPerturbed_def, map_add, map_add, spSelf_ab_eq_pertSingleFreqGen hp,
    spSelf_ab_eq_pertSingleFreqGen hp, spSelf_ab_eq_pertSingleFreqGen hp,
    pertCFactor_of_not_mem_pair hk₃1 hk₃2, pertCFactor_of_not_mem_pair hk₃1 hk₃2,
    pertCFactor_of_not_mem_pair hk₃1 hk₃2]; ring

theorem spSelf_solF6PerturbedWith_rstar {d : ℕ} [NeZero d] {k₀ : ZMod d}
    (hk₀ : k₀ ∈ halfFreqs d) (γ : ℂ) {p : ParamIndex}
    (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) {m k' k₃ : ZMod d} (hm : m ≠ 0) :
    spSelf p k' (m - k') k₃ (solF6PerturbedWith k₀ γ) = 0 := by
  rw [solF6PerturbedWith_def, map_mul]; have hk0_neg := halfFreqs_ne_neg hk₀
  by_cases hk₃ : k₃ = k₀ ∨ k₃ = -k₀
  · have hnu : spSelf p k' (m - k') k₃ (solZNuOnePerturbed k₀ γ) =
          spSelf p k' (m - k') k₃ (solZNu k₀ 1) := by
      rw [solZNuOnePerturbed_def, solZNu_def, genUNu_def, genOne_def]; rcases hp with rfl | rfl <;>
        simp [pertCFactor_of_mem_pair hk₃, spSelf_a_pertSingleFreqGen, spSelf_b_pertSingleFreqGen,
          spSelf_singleFreqGen]
    rw [spSelf_solZSynPerturbed_eq_solZSyn_of_mem_pair hk₃ hp, hnu, ← map_mul]
    exact solZSyn_mul_solZNu_hasZeroSet hk0_neg (ν := 1) (by simp) _
      (Or.inr ⟨p, hp, m, k', k₃, hm, rfl⟩)
  · push Not at hk₃
    have hsyn0 : spSelf p k' (m - k') k₃ (solZSynPerturbed k₀) = 0 := by
      rw [spSelf_solZSynPerturbed_of_not_mem_pair hk₃.1 hk₃.2 hp]
      by_cases hsame : m - k' = k'
      · rw [hsame]; linear_combination pertTail k₀ k₃ 1 * sfFactor_omega3_sum_sq_eq_zero k₀ k'
      · simp [sfFactor_mul_sub_eq_zero hm hsame]
    rw [hsyn0, zero_mul]

theorem spSelf_solF6PerturbedWith_rn {d : ℕ} [NeZero d] {k₀ : ZMod d}
    (hk₀ : k₀ ∈ halfFreqs d) (γ : ℂ) {p : ParamIndex}
    (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) (k' m : ZMod d) :
    spSelf p k' (-k') m (solF6PerturbedWith k₀ γ) =
      if k' = k₀ ∨ k' = -k₀ then 6 * pertTail k₀ m γ else 0 := by
  rw [solF6PerturbedWith_def, map_mul]; have hk0_neg := halfFreqs_ne_neg hk₀
  by_cases hm : m = k₀ ∨ m = -k₀
  · have htail0 : pertTail k₀ m γ = 0 := by
      have h1 : m ∉ (halfFreqs d).erase k₀ := by
        rcases hm with rfl | rfl <;>
          [simp; exact fun h => halfFreqs_not_mem_neg hk₀ (Finset.mem_of_mem_erase h)]
      have h2 : -m ∉ (halfFreqs d).erase k₀ := by
        rcases hm with rfl | rfl <;>
          [exact fun h => halfFreqs_not_mem_neg hk₀ (Finset.mem_of_mem_erase h); simp]
      simp [pertTail_def, h1, h2]
    rw [spSelf_solZSynPerturbed_eq_solZSyn_of_mem_pair hm hp,
      solZSyn_hasZeroSet_rc_rn hk0_neg _ (Or.inr ⟨p, hp, k', m, rfl⟩), zero_mul, htail0, mul_zero,
      ite_self]
  · push Not at hm; rw [spSelf_solZSynPerturbed_of_not_mem_pair hm.1 hm.2 hp]
    have hnu : spSelf p k' (-k') m (solZNuOnePerturbed k₀ γ) =
          2 * (sfFactor k₀ k' 1 * sfFactor k₀ (-k') 1) * pertTail k₀ m γ := by
      have hneg1 : sfFactor k₀ k' (-1) * sfFactor k₀ (-k') (-1) =
          sfFactor k₀ k' 1 * sfFactor k₀ (-k') 1 :=
        freq_cases k₀ (by simp [sfFactor_self, sfFactor_neg hk0_neg])
          (by simp [sfFactor_self, sfFactor_neg hk0_neg])
          (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2]) k'
      rw [solZNuOnePerturbed_def, map_add]; rcases hp with rfl | rfl <;>
        [simp [spSelf_a_pertSingleFreqGen, pertCFactor_of_not_mem_pair hm.1 hm.2];
         simp [spSelf_b_pertSingleFreqGen, pertCFactor_of_not_mem_pair hm.1 hm.2, hneg1]] <;> ring
    have htail1 : pertTail k₀ m 1 * pertTail k₀ m γ = pertTail k₀ m γ := by
      rw [pertTail_def, pertTail_def]; split_ifs <;> simp
    rw [hnu]
    refine freq_cases k₀ ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k' <;>
    · simp only [neg_neg, sfFactor_self, sfFactor_neg hk0_neg, star_star, star_omega3_mul,
        omega3_mul_star, star_one, true_or, or_true, ↓reduceIte]; linear_combination 6 * htail1
private theorem sum_k_ite_eq_or_neg {d : ℕ} [NeZero d] {M : Type*} [AddCommMonoid M] {k : ZMod d}
    (hk : k ≠ -k) (v : M) : (∑ k' : ZMod d, if k' = k ∨ k' = -k then v else 0) = v + v := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({k} ∪ {-k})) (fun k' _ hk' => ite_eq_right_iff.mpr
      fun h => False.elim (hk' (by simpa using h))),
    Finset.sum_congr rfl fun k' hk' => ite_eq_left_iff.mpr fun h => False.elim (h (by simpa using
      hk')), Finset.sum_union (by simp [hk]), Finset.sum_singleton, Finset.sum_singleton]
private theorem sum_rn_solF6PerturbedWith {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d)
    (γ : ℂ) {p : ParamIndex} (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex))
    (m : ZMod d) :
    (∑ k' : ZMod d, spSelf p k' (-k') m (solF6PerturbedWith k₀ γ)) = 12 * pertTail k₀ m γ := by
  rw [Finset.sum_congr rfl fun k' _ => spSelf_solF6PerturbedWith_rn hk₀ γ hp k' m,
    sum_k_ite_eq_or_neg (halfFreqs_ne_neg hk₀)]; ring
private theorem sum_rn_solF4 {d : ℕ} [NeZero d] {k : ZMod d} (hk : k ≠ -k) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    {p : ParamIndex} (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) (m : ZMod d) :
    (∑ k' : ZMod d, spSelf p k' (-k') m (solF4 k ξ)) =
      if m = k then 4 * (1 + Complex.I) else if m = -k then 4 * (1 - Complex.I) else 0 := by
  rw [Finset.sum_congr rfl fun k' _ => solF4_spSelf_rn hk hξ hp k' m, sum_k_ite_eq_or_neg hk]
  split_ifs <;> ring
private theorem sum_rn_erase_solF4 {d : ℕ} [NeZero d] (k₀ : ZMod d) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    {p : ParamIndex} (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) (m : ZMod d) :
    (∑ k' : ZMod d, spSelf p k' (-k') m (∑ k ∈ (halfFreqs d).erase k₀, solF4 k ξ)) =
      4 * pertTail k₀ m (1 + Complex.I) := by
  simp_rw [map_sum]; rw [Finset.sum_comm, pertTail_def, Finset.sum_congr rfl fun k hk =>
    sum_rn_solF4 (halfFreqs_ne_neg (Finset.mem_of_mem_erase hk)) hξ hp m]
  by_cases hm1 : m ∈ (halfFreqs d).erase k₀
  · simp only [hm1, ↓reduceIte]
    rw [Finset.sum_eq_single m (fun k hk hne => by
      have h2 : m ≠ -k := fun h =>
        halfFreqs_not_mem_neg (Finset.mem_of_mem_erase hk) (h ▸ Finset.mem_of_mem_erase hm1)
      simp only [Ne.symm hne, h2, ↓reduceIte]) (fun h => False.elim (h hm1))]; simp
  · by_cases hm2 : -m ∈ (halfFreqs d).erase k₀
    · simp only [hm1, hm2, ↓reduceIte, star_add, star_one, Complex.star_def, Complex.conj_I]
      rw [Finset.sum_eq_single (-m) (fun k hk hne => by
        simp only [show m ≠ k from fun h => hm1 (h ▸ hk),
          show m ≠ -k from fun h => hne (by rw [h, neg_neg]), ↓reduceIte])
        (fun h => False.elim (h hm2))]
      have hne_neg : m ≠ -m :=
        fun h => halfFreqs_ne_neg (Finset.mem_of_mem_erase hm2) (congr_arg Neg.neg h)
      rw [ite_eq_right_iff.mpr fun h => False.elim (hne_neg h),
        ite_eq_left_iff.mpr fun h => False.elim (h (neg_neg m).symm)]; ring
    · simp only [hm1, hm2, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun k hk => ?_
      simp only [show m ≠ k from fun h => hm1 (h ▸ hk),
        show m ≠ -k from fun h => hm2 (by rw [h, neg_neg]; exact hk), ↓reduceIte]
theorem solF6PerturbedWith_unscaled_sum_rn_eq_zero {d : ℕ} [NeZero d] {k₀ : ZMod d}
    (hk₀ : k₀ ∈ halfFreqs d) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {p : ParamIndex}
    (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) {m : ZMod d}
    (hm : m ∈ (halfFreqs d).erase k₀) :
    (∑ k' : ZMod d, spSelf p k' (-k') m
      (solF6PerturbedWith k₀ (-(1 + Complex.I) / 3) +
        ∑ k ∈ (halfFreqs d).erase k₀, solF4 k ξ)) = 0 := by
  simp_rw [map_add]
  rw [Finset.sum_add_distrib, sum_rn_solF6PerturbedWith hk₀ _ hp m, sum_rn_erase_solF4 k₀ hξ hp m]
  simp only [pertTail_def, hm, ↓reduceIte]; ring
theorem solF46_sum_rn_eq_zero {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {scale6 scale4 : ℂ} (hscale6 : scale6 ^ 3 = (6 : ℂ)⁻¹)
    (hscale4 : scale4 ^ 3 = (4 : ℂ)⁻¹) {p : ParamIndex}
    (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) (m : ZMod d) :
    (∑ k' : ZMod d, spSelf p k' (-k') m (solF46 k₀ ξ scale6 scale4)) = 0 := by
  rw [solF46_def, solF6Perturbed_def]; simp_rw [map_add, spSelf_smul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_rn_solF6PerturbedWith hk₀ _ hp m, sum_rn_erase_solF4 k₀ hξ hp m]
  have hscale_tail :
      pertTail k₀ m (-(1 + Complex.I) / 2) = (-1 / 2) * pertTail k₀ m (1 + Complex.I) := by
    rw [pertTail_def, pertTail_def]; split_ifs
    · ring
    · simp only [star_div₀, star_neg, star_add, star_one, Complex.star_def, Complex.conj_I,
        map_ofNat]; ring
    · ring
  rw [hscale_tail, hscale6, hscale4]; ring
theorem solF46_not_satisfiesSufficientGlobalCond {d : ℕ} [NeZero d] (hd5 : 5 ≤ d) {k₀ : ZMod d}
    (hk₀ : k₀ ∈ halfFreqs d) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (scale6 : ℂ) {scale4 : ℂ}
    (hscale4 : scale4 ^ 3 = (4 : ℂ)⁻¹) :
    (∃ k : ZMod d, k ≠ 0 ∧ spSelf .a k (-k) k (solF46 k₀ ξ scale6 scale4) ≠ 0) ∧
      ¬SatisfiesSufficientGlobalCond (solF46 k₀ ξ scale6 scale4) := by
  obtain ⟨k, hk_er⟩ := Finset.card_pos.mp (show 1 ≤ ((halfFreqs d).erase k₀).card by
    rw [Finset.card_erase_of_mem hk₀, halfFreqs_card]; omega)
  have hk_half := Finset.mem_of_mem_erase hk_er
  have hnot_pair : ¬(k = k₀ ∨ k = -k₀) := by
    rintro (rfl | h) <;> [exact (Finset.mem_erase.mp hk_er).1 rfl;
      exact halfFreqs_not_mem_neg hk₀ (h ▸ hk_half)]
  have hval : spSelf .a k (-k) k (solF46 k₀ ξ scale6 scale4) = (1 + Complex.I) / 2 := by
    rw [solF46_def, solF6Perturbed_def, map_add, spSelf_smul, spSelf_smul,
      spSelf_solF6PerturbedWith_rn hk₀ _ (by simp) k k,
      ite_eq_right_iff.mpr fun h => False.elim (hnot_pair h), mul_zero, zero_add,
      map_sum, Finset.sum_eq_single k (fun k' hk'_er hne => by
        have hk'_half := Finset.mem_of_mem_erase hk'_er
        rw [solF4_spSelf_rn (halfFreqs_ne_neg hk'_half) hξ (by simp) k k]
        have hne2 : k ≠ -k' := fun h => halfFreqs_not_mem_neg hk'_half (h ▸ hk_half)
        simp only [Ne.symm hne, hne2, or_self, ↓reduceIte]) (fun h => False.elim (h hk_er)),
      (solF4_spSelf_rn_ne_zero (halfFreqs_ne_neg hk_half) hξ).1, hscale4]; ring
  have hne0 : spSelf .a k (-k) k (solF46 k₀ ξ scale6 scale4) ≠ 0 :=
    fun h0 => by have hre := congr_arg Complex.re h0; rw [hval] at hre; norm_num at hre
  exact ⟨⟨k, halfFreqs_ne_zero hk_half, hne0⟩,
    fun hcond => hne0 (((satisfiesSufficientGlobalCond_iff _).mp hcond).2.2.1 .a (by simp) k k)⟩
theorem solF46_spectralLoss_eq_zero {d : ℕ} [NeZero d] (hd : Odd d) {k₀ : ZMod d}
    (hk₀ : k₀ ∈ halfFreqs d) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {scale6 scale4 : ℂ}
    (hscale6 : scale6 ^ 3 = (6 : ℂ)⁻¹) (hscale4 : scale4 ^ 3 = (4 : ℂ)⁻¹) :
    spectralLoss (solF46 k₀ ξ scale6 scale4) = 0 ∧
      spectralLossReal (solF46 k₀ ξ scale6 scale4) = 0 := by
  refine spectralLoss_eq_zero_of_sum_rn_zero ?_ ?_ fun p hp m _ =>
    solF46_sum_rn_eq_zero hk₀ hξ hscale6 hscale4 hp m
  · rintro r ⟨k', hk', rfl⟩
    rw [solF46_def, solF6Perturbed_def, map_add, spCross_smul, spCross_smul,
      spCross_solF6PerturbedWith hk₀, map_sum, Finset.sum_congr rfl fun k hk =>
        solF4_spCross_self (halfFreqs_ne_neg (Finset.mem_of_mem_erase hk)) hξ k', hscale6, hscale4]
    by_cases hk0' : k' = k₀ ∨ k' = -k₀
    · have hsum0 :
          (∑ k ∈ (halfFreqs d).erase k₀, if k' = k ∨ k' = -k then (4 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk_ne := (Finset.mem_erase.mp hk).1; have hk_half := Finset.mem_of_mem_erase hk
          have h1 : k' ≠ k := by
            rcases hk0' with rfl | rfl <;>
              [exact Ne.symm hk_ne; exact fun h => halfFreqs_not_mem_neg hk₀ (h ▸ hk_half)]
          have h2 : k' ≠ -k := by
            rcases hk0' with rfl | rfl <;>
              [exact fun h => halfFreqs_not_mem_neg hk_half (h ▸ hk₀);
               exact fun h => hk_ne (neg_inj.mp h).symm]
          simp only [h1, h2, or_self, ↓reduceIte]
      rw [hsum0]; rcases hk0' with rfl | rfl <;>
        simp [halfFreqs_ne_neg hk₀, Ne.symm (halfFreqs_ne_neg hk₀)]
    · have hnot : ¬((k' = k₀ ∧ k' = k₀ ∧ k' = k₀) ∨ (k' = -k₀ ∧ k' = -k₀ ∧ k' = -k₀)) :=
        fun h => hk0' (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
      have hfull := sum_halfFreqs_ite_eq_or_neg hd k' hk' (4 : ℂ)
      rw [← Finset.add_sum_erase _ _ hk₀, ite_eq_right_iff.mpr fun h => False.elim (hk0' h),
        zero_add] at hfull
      rw [ite_eq_right_iff.mpr fun h => False.elim (hnot h), hfull]; norm_num
  · rintro r (⟨k₁, k₂, k₃, hne, rfl⟩ | ⟨p, hp, m, k', k₃, hm, rfl⟩)
    · have hnot : ¬((k₁ = k₀ ∧ k₂ = k₀ ∧ k₃ = k₀) ∨ (k₁ = -k₀ ∧ k₂ = -k₀ ∧ k₃ = -k₀)) :=
        fun h => hne (by rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩)
      rw [solF46_def, solF6Perturbed_def, map_add, spCross_smul, spCross_smul,
        spCross_solF6PerturbedWith hk₀, ite_eq_right_iff.mpr fun h => False.elim (hnot h),
        mul_zero, zero_add, map_sum, Finset.sum_eq_zero fun k hk => solF4_hasZeroSet_rc_rstar
          (halfFreqs_ne_neg (Finset.mem_of_mem_erase hk)) hξ _ (Or.inl ⟨k₁, k₂, k₃, hne, rfl⟩),
        mul_zero]
    · rw [solF46_def, solF6Perturbed_def, map_add, spSelf_smul, spSelf_smul,
        spSelf_solF6PerturbedWith_rstar hk₀ _ hp hm, mul_zero, zero_add, map_sum,
        Finset.sum_eq_zero fun k hk => solF4_hasZeroSet_rc_rstar
          (halfFreqs_ne_neg (Finset.mem_of_mem_erase hk)) hξ _
          (Or.inr ⟨p, hp, m, k', k₃, hm, rfl⟩), mul_zero]

/-- Canonical real-scaled mixed order-$4/6$ global solution $\mathbf{z}_{F4/6}$. -/
noncomputable def solF46Real {d : ℕ} (k₀ : ZMod d) (ξ : ℂ) : WeightSpace (ZMod d) :=
  solF46 k₀ ξ (realInvCubeRoot 6) (realInvCubeRoot 4)
theorem solF46Real_def {d : ℕ} (k₀ : ZMod d) (ξ : ℂ) :
    solF46Real k₀ ξ = solF46 k₀ ξ (realInvCubeRoot 6) (realInvCubeRoot 4) := by rfl
theorem solF46Real_ord {d : ℕ} [NeZero d] (hd : Odd d) {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d)
    (ξ : ℂ) : (solF46Real k₀ ξ).ord = 2 * d ∧ (5 ≤ d → (solF46Real k₀ ξ).ord < 3 * (d - 1)) :=
  solF46_ord hd hk₀ ξ _ _
theorem solF46Real_isHermitian {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d)
    (ξ : ℂ) : (solF46Real k₀ ξ).IsHermitian :=
  (WeightSpace.IsHermitian.smul_of_star_eq (star_realInvCubeRoot 6)
    (solF6Perturbed_isHermitian hk₀)).add (WeightSpace.IsHermitian.smul_of_star_eq
      (star_realInvCubeRoot 4) (WeightSpace.IsHermitian.sum _ _ fun _ hk =>
        solF4_isHermitian (halfFreqs_ne_neg (Finset.mem_of_mem_erase hk)) ξ))
theorem solF46Real_isZeroDC {d : ℕ} [NeZero d] {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d) (ξ : ℂ) :
    (solF46Real k₀ ξ).IsZeroDC :=
  (WeightSpace.IsZeroDC.smul _ (solF6Perturbed_isZeroDC hk₀)).add
    (WeightSpace.IsZeroDC.smul _ (WeightSpace.IsZeroDC.sum _ _ fun _ hk =>
      solF4_isZeroDC (halfFreqs_ne_zero (Finset.mem_of_mem_erase hk)) ξ))
theorem solF46Real_not_satisfiesSufficientGlobalCond {d : ℕ} [NeZero d] (hd5 : 5 ≤ d)
    {k₀ : ZMod d} (hk₀ : k₀ ∈ halfFreqs d) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    (∃ k : ZMod d, k ≠ 0 ∧ spSelf .a k (-k) k (solF46Real k₀ ξ) ≠ 0) ∧
      ¬SatisfiesSufficientGlobalCond (solF46Real k₀ ξ) :=
  solF46_not_satisfiesSufficientGlobalCond hd5 hk₀ hξ _
    (by simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 4))
theorem solF46Real_spatialLoss_eq_zero {d : ℕ} [NeZero d] (hd : Odd d) {k₀ : ZMod d}
    (hk₀ : k₀ ∈ halfFreqs d) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    spatialLoss (ZMod.stdAddCharEquiv d) (solF46Real k₀ ξ) = 0 := by
  rw [spatialLoss_eq_spectralLossReal _ (solF46Real_isHermitian hk₀ ξ) (solF46Real_isZeroDC hk₀ ξ)]
  exact (solF46_spectralLoss_eq_zero hd hk₀ hξ
    (by simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 6))
    (by simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 4))).2

/-! #### Counterexamples for Unscaled Bias and Literal Corollary 1 (`co:algebraoptimizer`) -/

/-- Any weight $\mathbf{z} \in \mathcal{Z}$ with nonzero total $R_{\mathrm{n}}$ sum
$\sum_{k'} (r_{a, k', -k', k}(\mathbf{z}) + r_{b, k', -k', k}(\mathbf{z})) \neq 0$ at some
$k \neq 0$ has strictly positive real spectral loss. -/
theorem spectralLossReal_pos_of_rn_sum_ne_zero {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} {k : K} (hk : k ≠ 0)
    (hrn : ∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z) ≠ 0) :
    0 < spectralLossReal z := by
  have hAt_pos : 0 < (spectralLossAt z k).re + 1 := by
    rw [spectralLossAt_re]
    have h1 : ‖spCross k k k z‖ ^ 2 ≤ ∑ k₁ : K, ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2 :=
      (Finset.single_le_sum (f := fun k₂ => ‖spCross k k₂ k z‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun k₁ => ∑ k₂ : K,
        ‖spCross k₁ k₂ k z‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ k))
    have h2 : (spCross k k k z).re ^ 2 + (spCross k k k z).im ^ 2 = ‖spCross k k k z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h3 : 0 < (1 / 4 : ℝ) *
        ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ ^ 2 := by
      have hn := norm_pos_iff.mpr hrn; positivity
    have h4 : 0 ≤ (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K), (‖∑ k' : K, spSelf .a k'
        (m - k') k z‖ ^ 2 + ‖∑ k' : K, spSelf .b k' (m - k') k z‖ ^ 2) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
    linarith [sq_nonneg ((spCross k k k z).re - 1), sq_nonneg (spCross k k k z).im]
  have hpos_card : 1 ≤ Fintype.card K := Fintype.card_pos
  have hre : spectralLossReal z = (Fintype.card K : ℝ)⁻¹ *
      ∑ k'' ∈ Finset.univ.erase (0 : K), ((spectralLossAt z k'').re + 1) := by
    have hd : (((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)).re =
        ((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) := by
      rw [show ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ) =
        ((((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    change (((Fintype.card K : ℂ)⁻¹) * (∑ k'' ∈ Finset.univ.erase (0 : K), spectralLossAt z k'') +
      ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)).re = _
    rw [Complex.add_re, Complex.mul_re, show ((Fintype.card K : ℂ)⁻¹).re = (Fintype.card K : ℝ)⁻¹
      by simp, show ((Fintype.card K : ℂ)⁻¹).im = 0 by simp, zero_mul, sub_zero, Complex.re_sum,
      hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hpos_card]; ring
  rw [hre]; exact mul_pos (inv_pos.mpr (by exact_mod_cast hpos_card)) (lt_of_lt_of_le hAt_pos
    (Finset.single_le_sum (fun k'' _ => spectralLossAt_re_add_one_nonneg z k'')
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)))

theorem solF46_unscaled_bias_counterexample :
    let z_bad : WeightSpace (ZMod 5) :=
      realInvCubeRoot 6 • solF6PerturbedWith (1 : ZMod 5) (-(1 + Complex.I) / 3) +
        realInvCubeRoot 4 • ∑ k ∈ (halfFreqs 5).erase 1, solF4 k 1
    (∑ k' : ZMod 5, spSelf .a k' (-k') (2 : ZMod 5) z_bad) = (1 + Complex.I) / 3 ∧
      (1 + Complex.I) / 3 ≠ 0 ∧ spectralLossReal z_bad ≠ 0 := by
  intro z_bad
  have hk0 : (1 : ZMod 5) ∈ halfFreqs 5 := by rw [mem_halfFreqs_iff]; decide
  have hm : (2 : ZMod 5) ∈ (halfFreqs 5).erase 1 := by
    rw [Finset.mem_erase, mem_halfFreqs_iff]; decide
  have hc6 : (realInvCubeRoot 6) ^ 3 = (6 : ℂ)⁻¹ := by
    simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 6)
  have hc4 : (realInvCubeRoot 4) ^ 3 = (4 : ℂ)⁻¹ := by
    simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 4)
  have heval : ∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
      (∑ k' : ZMod 5, spSelf p k' (-k') (2 : ZMod 5) z_bad) = (1 + Complex.I) / 3 := fun p hp => by
    simp_rw [z_bad, map_add, spSelf_smul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_rn_solF6PerturbedWith hk0 _ hp (2 : ZMod 5), sum_rn_erase_solF4 1 (by simp) hp 2]
    simp only [pertTail_def, hm, ↓reduceIte, hc6, hc4]; ring
  have ha := heval .a (by simp); have hb := heval .b (by simp)
  have hrn : ∑ k' : ZMod 5,
      (spSelf .a k' (-k') (2 : ZMod 5) z_bad + spSelf .b k' (-k') (2 : ZMod 5) z_bad) ≠ 0 := by
    rw [Finset.sum_add_distrib, ha, hb]
    intro h0; have hre := congr_arg Complex.re h0; norm_num at hre
  exact ⟨ha, fun h0 => by have hre := congr_arg Complex.re h0; norm_num at hre,
    (spectralLossReal_pos_of_rn_sum_ne_zero (by decide) hrn).ne'⟩

/-- Counterexample disproving literal Corollary 1 (`co:algebraoptimizer`,
`neurips2025.tex:341-344`) when `z` achieves global optimality (`spectralLossReal z = 0`) without
satisfying `SatisfiesSufficientGlobalCond z`: for `z := solF46Real (1 : ZMod 5) 1` and the
Hermitian zero-DC unit weight `y := genOne 1 + singleFreqGen (2 : ZMod 5) 2 2 (1 / 4)`,
multiplying by `y` breaks the cross-frequency $R_{\mathrm{n}}$ cancellation at $m = 2$, yielding
$\sum_{k'} r_{p, k', -k', 2}(\mathbf{z} * \mathbf{y}) = 1 + i$ ($p \in \{a, b\}$) and strictly
positive spectral and spatial loss. -/
theorem cor1_non_sufficient_mul_unit_counterexample :
    let z : WeightSpace (ZMod 5) := solF46Real (1 : ZMod 5) 1
    let y : WeightSpace (ZMod 5) := genOne (1 : ZMod 5) + singleFreqGen (2 : ZMod 5) 2 2 (1 / 4)
    z.IsHermitian ∧ z.IsZeroDC ∧ spectralLossReal z = 0 ∧
      spatialLoss (ZMod.stdAddCharEquiv 5) z = 0 ∧ ¬SatisfiesSufficientGlobalCond z ∧
      y.IsHermitian ∧ y.IsZeroDC ∧ IsUnitWeight y ∧
      (z * y).IsHermitian ∧ (z * y).IsZeroDC ∧
      0 < spectralLossReal (z * y) ∧ spatialLoss (ZMod.stdAddCharEquiv 5) (z * y) ≠ 0 := by
  intro z y
  have hk₀ : (1 : ZMod 5) ∈ halfFreqs 5 := by rw [mem_halfFreqs_iff]; decide
  have hz_h := solF46Real_isHermitian hk₀ 1; have hz_dc := solF46Real_isZeroDC hk₀ 1
  have hz_sp := solF46Real_spatialLoss_eq_zero (by decide) hk₀ (ξ := 1) (by simp)
  have hz_sr : spectralLossReal z = 0 := by
    rwa [spatialLoss_eq_spectralLossReal _ hz_h hz_dc] at hz_sp
  have hz_ns := (solF46Real_not_satisfiesSufficientGlobalCond (by decide) hk₀ (ξ := 1) (by simp)).2
  have hy_h := (genOne_isHermitian (by decide : (1 : ZMod 5) ≠ -1)).add
    (singleFreqGen_isHermitian (by decide : (2 : ZMod 5) ≠ -2) 2 2 (1 / 4))
  have hy_dc := (genOne_isZeroDC (by decide : (1 : ZMod 5) ≠ 0)).add
    (singleFreqGen_isZeroDC (by decide : (2 : ZMod 5) ≠ 0) 2 2 (1 / 4))
  have h5 : ∀ k : ZMod 5, k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 := by decide
  have hsf1 (v : ℂ) : sfFactor (1 : ZMod 5) 0 v = 0 ∧ sfFactor (1 : ZMod 5) 1 v = v ∧
      sfFactor (1 : ZMod 5) (-1) v = star v ∧ sfFactor (1 : ZMod 5) 2 v = 0 ∧
      sfFactor (1 : ZMod 5) (-2) v = 0 :=
    ⟨sfFactor_of_ne (k := 1) (k' := 0) (by decide) (by decide) v, sfFactor_self 1 v,
      sfFactor_neg (k := 1) (by decide) v, sfFactor_of_ne (k := 1) (k' := 2) (by decide)
      (by decide) v, sfFactor_of_ne (k := 1) (k' := -2) (by decide) (by decide) v⟩
  have hsf2 (v : ℂ) : sfFactor (2 : ZMod 5) 0 v = 0 ∧ sfFactor (2 : ZMod 5) 1 v = 0 ∧
      sfFactor (2 : ZMod 5) (-1) v = 0 ∧ sfFactor (2 : ZMod 5) 2 v = v ∧
      sfFactor (2 : ZMod 5) (-2) v = star v :=
    ⟨sfFactor_of_ne (k := 2) (k' := 0) (by decide) (by decide) v, sfFactor_of_ne (k := 2)
      (k' := 1) (by decide) (by decide) v, sfFactor_of_ne (k := 2) (k' := -1) (by decide)
      (by decide) v, sfFactor_self 2 v, sfFactor_neg (k := 2) (by decide) v⟩
  have hy_u : IsUnitWeight y := (isUnitWeight_iff _).mpr fun k hk => by
    dsimp [y]; rw [map_add, genOne_def, spCross_singleFreqGen, spCross_singleFreqGen]
    rcases h5 k with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hk rfl)
    all_goals (simp only [hsf1, hsf2, star_one, star_div₀, star_ofNat, mul_zero, add_zero,
      zero_add]; norm_num)
  have hc4 : (realInvCubeRoot 4) ^ 3 = (4 : ℂ)⁻¹ := by
    simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 4)
  have herase : (halfFreqs 5).erase (1 : ZMod 5) = {2} := by
    ext x; rw [Finset.mem_erase, mem_halfFreqs_iff]; revert x; decide
  have hzy_sum : ∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
      ∑ k' : ZMod 5, spSelf p k' (-k') (2 : ZMod 5) (z * y) = 1 + Complex.I := fun p hp => by
    have hy_sp : ∀ k' : ZMod 5, spSelf p k' (-k') (2 : ZMod 5) y =
        if k' = 2 ∨ k' = -2 then 1 else 0 := fun k' => by
      dsimp [y]; rw [map_add, genOne_def, spSelf_singleFreqGen, spSelf_singleFreqGen]
      rcases hp with rfl | rfl <;> rcases h5 k' with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [paramTriple_a, paramTriple_b, hsf1, hsf2, neg_neg, star_one, star_ofNat,
          mul_zero, zero_mul, add_zero, zero_add];
         split_ifs with h <;> first | exact absurd h (by decide) | norm_num)
    have hz_sp2 : ∀ k' ∈ ({(2 : ZMod 5), -2} : Finset (ZMod 5)),
        spSelf p k' (-k') (2 : ZMod 5) z = (1 + Complex.I) / 2 := fun k' hk' => by
      have hk'2 : k' = 2 ∨ k' = -2 := by simpa using hk'
      have hnp : ¬(k' = 1 ∨ k' = -1) := by rcases hk'2 with rfl | rfl <;> decide
      change spSelf p k' (-k') 2 (solF46Real (1 : ZMod 5) 1) = _
      rw [solF46Real_def, solF46_def, solF6Perturbed_def, map_add, spSelf_smul, spSelf_smul,
        spSelf_solF6PerturbedWith_rn hk₀ _ hp k' 2, ite_eq_right_iff.mpr fun h => False.elim
        (hnp h), mul_zero, zero_add, herase, Finset.sum_singleton, solF4_spSelf_rn (by decide)
        (ξ := 1) (by simp) hp k' 2, ite_eq_left_iff.mpr fun h => False.elim (h hk'2),
        ite_eq_left_iff.mpr fun h => False.elim (h rfl), hc4]; ring
    simp_rw [map_mul, hy_sp, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ {(2 : ZMod 5), -2}) (fun k' _ hk' =>
      ite_eq_right_iff.mpr fun h => False.elim (hk' (by simpa using h))), Finset.sum_congr rfl
      fun k' hk' => by rw [ite_eq_left_iff.mpr fun h => False.elim (h (by simpa using hk')),
        hz_sp2 k' hk'], Finset.sum_pair (by decide)]; ring
  have hrn : ∑ k' : ZMod 5, (spSelf .a k' (-k') (2 : ZMod 5) (z * y) +
      spSelf .b k' (-k') (2 : ZMod 5) (z * y)) ≠ 0 := by
    rw [Finset.sum_add_distrib, hzy_sum .a (by simp), hzy_sum .b (by simp)]
    intro h0; have hre := congr_arg Complex.re h0; norm_num at hre
  have hpos := spectralLossReal_pos_of_rn_sum_ne_zero (z := z * y) (k := (2 : ZMod 5))
    (by decide) hrn
  refine ⟨hz_h, hz_dc, hz_sr, hz_sp, hz_ns, hy_h, hy_dc, hy_u, hz_h.mul hy_h, hz_dc.mul hy_dc,
    hpos, ?_⟩
  rw [spatialLoss_eq_spectralLossReal _ (hz_h.mul hy_h) (hz_dc.mul hy_dc)]; exact hpos.ne'

end Papers.arxiv_2410_01779
