module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Lihong Feng, Peter Benner,
   "Estimates of the Kolmogorov n-width for nonlinear transformations with application to
   distributed-parameter control systems", arXiv:2403.06029 (v2),
   https://arxiv.org/abs/2403.06029, DOI: https://doi.org/10.1109/LCSYS.2024.3418314. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06029.SchrodingerWell
public import Papers.arxiv_2403_06029.ErrataCorollary2Setup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexample to Corollary 2 (`dn_schrodinger`) with $\|\mu\|_{L^2}$ at $n = 1$

In Section 6 of Alexander Zuyev, Lihong Feng, and Peter Benner
(*Estimates of the Kolmogorov n-width for nonlinear transformations with application to
distributed-parameter control systems*, `Kolmogorov-width-preprint_1_.tex`, `arXiv:2403.06029v2`,
lines 103, 128, 646, 652, 657–664), the index set is $\mathbb{N} = \{1, 2, \dots\}$ and
Corollary 2 (`dn_schrodinger`, Eq. (6.3)) is stated with $\|\mu\|_{L^2(0, 1)}$ in place of the
true operator norm $\|B\| = \|\mu\|_{L^\infty(0, 1)}$.

While `Errata.lean` already refutes Eq. (6.3) with $\|\mu\|_{L^2}$ at `n = 0`
(`corollary2_dn_schrodinger_false_with_L2Norm`), this module constructs a smooth two-bump
counterexample at **`n = 1`** (which belongs to $\mathbb{N} = \{1, 2, \dots\}$!) satisfying all
domain and regularity hypotheses ($\phi_0 \in D(A) = H^2((0, 1); \mathbb{C}) \cap H^1_0((0, 1);
\mathbb{C})$ with $\|\phi_0\|_H = 1$, $\mu \in C^2([0, 1]) \cap D(A)$ with
$\|\mu\|_{L^2(0, 1)} < 1$, and $K = \{u_+, 0, -u_+\} \subseteq L^2(0, T)$ with
$d_1(K)_{L^2(0, T)} = 0$), proving that both the complex and real affine Kolmogorov $1$-widths
$d_1(\mathcal{R}_T(\phi_0))_{\mathbb{C}} \le d_1(\mathcal{R}_T(\phi_0))_{\mathbb{R}}$ strictly
exceed the Corollary 2 upper bound with $\|\mu\|_{L^2(0, 1)}$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_06029

open Filter MeasureTheory Set intervalIntegral
open scoped Real ENNReal NNReal InnerProductSpace Topology


section WidthGeometryAndMainTheorem

private lemma norm_sub_smul_sq_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : E} (hw : ‖w‖ = 1) (z : E) (β : ℂ) :
    ‖z‖ ^ 2 - ‖⟪w, z⟫_ℂ‖ ^ 2 ≤ ‖z - β • w‖ ^ 2 := by
  let zPerp : E := z - ⟪w, z⟫_ℂ • w
  have horth : ⟪zPerp, w⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hw, ← inner_conj_symm w z]
    simp
  have hsplit : z - β • w = zPerp + (⟪w, z⟫_ℂ - β) • w := by
    dsimp [zPerp]
    rw [sub_smul]
    abel
  have horth2 : ⟪zPerp, (⟪w, z⟫_ℂ - β) • w⟫_ℂ = 0 := by
    rw [inner_smul_right, horth, mul_zero]
  have hpyth : ‖z - β • w‖ ^ 2 = ‖zPerp‖ ^ 2 + ‖(⟪w, z⟫_ℂ - β) • w‖ ^ 2 := by
    rw [hsplit]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
  have hzp : ‖zPerp‖ ^ 2 = ‖z‖ ^ 2 - ‖⟪w, z⟫_ℂ‖ ^ 2 := by
    have hsplit_z : z = zPerp + ⟪w, z⟫_ℂ • w := by dsimp [zPerp]; abel
    have horth_z : ⟪zPerp, ⟪w, z⟫_ℂ • w⟫_ℂ = 0 := by
      rw [inner_smul_right, horth, mul_zero]
    have hzpyth : ‖z‖ ^ 2 = ‖zPerp‖ ^ 2 + ‖⟪w, z⟫_ℂ • w‖ ^ 2 := by
      nth_rw 1 [hsplit_z]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_z
    rw [norm_smul, hw, mul_one] at hzpyth
    linarith
  have hnonneg : 0 ≤ ‖(⟪w, z⟫_ℂ - β) • w‖ ^ 2 := sq_nonneg _
  linarith

private lemma bessel_two_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0) (w : E) :
    ‖⟪e₁, w⟫_ℂ‖ ^ 2 + ‖⟪e₂, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  let r : E := w - ⟪e₁, w⟫_ℂ • e₁ - ⟪e₂, w⟫_ℂ • e₂
  have hre1 : ⟪e₁, r⟫_ℂ = 0 := by
    simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁, horth]
  have hre2 : ⟪e₂, r⟫_ℂ = 0 := by
    have horth21 : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
    simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₂, horth21]
  have hw_eq : w = r + (⟪e₁, w⟫_ℂ • e₁ + ⟪e₂, w⟫_ℂ • e₂) := by
    dsimp [r]; abel
  have hperp1 : ⟪r, ⟪e₁, w⟫_ℂ • e₁ + ⟪e₂, w⟫_ℂ • e₂⟫_ℂ = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      ← inner_conj_symm r e₁, hre1, map_zero, mul_zero,
      ← inner_conj_symm r e₂, hre2, map_zero, mul_zero, add_zero]
  have hperp2 : ⟪⟪e₁, w⟫_ℂ • e₁, ⟪e₂, w⟫_ℂ • e₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have h1 : ‖w‖ ^ 2 = ‖r‖ ^ 2 + ‖⟪e₁, w⟫_ℂ • e₁ + ⟪e₂, w⟫_ℂ • e₂‖ ^ 2 := by
    nth_rw 1 [hw_eq]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp1
  have h2 : ‖⟪e₁, w⟫_ℂ • e₁ + ⟪e₂, w⟫_ℂ • e₂‖ ^ 2 =
      ‖⟪e₁, w⟫_ℂ • e₁‖ ^ 2 + ‖⟪e₂, w⟫_ℂ • e₂‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp2
  rw [h2, norm_smul, he₁, mul_one, norm_smul, he₂, mul_one] at h1
  linarith [sq_nonneg ‖r‖]

private lemma affineKolmogorovWidth_complex_three_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℂ = 0) {v₁ v₂ y₁ y₂ y₃ : E} (hv₁ : y₁ - y₃ = v₁)
    (hv₂ : y₁ + y₃ - (2 : ℂ) • y₂ = v₂) {α₁ α₂ η₁ η₂ ε : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hη₁ : ‖v₁ - (α₁ : ℂ) • e₁‖ ≤ η₁) (hη₂ : ‖v₂ - (α₂ : ℂ) • e₂‖ ≤ η₂)
    (hε₁ : 2 * ε ≤ (1 / 2 : ℝ) * α₁ - η₁) (hε₂ : 4 * ε ≤ (1 / 2 : ℝ) * α₂ - η₂) :
    ε ≤ affineKolmogorovWidth ℂ ({y₁, y₂, y₃} : Set E) 1 := by
  have hbdd : Bornology.IsBounded ({y₁, y₂, y₃} : Set E) := by simp
  rw [le_affineKolmogorovWidth_iff hbdd]
  intro W hW_rank
  by_contra hlt
  push Not at hlt
  let ε' := (worstSetApproxError ({y₁, y₂, y₃} : Set E) W + ε) / 2
  have hε'_gt : worstSetApproxError ({y₁, y₂, y₃} : Set E) W < ε' := by dsimp [ε']; linarith
  have hε'_lt : ε' < ε := by dsimp [ε']; linarith
  obtain ⟨c₀, hc₀⟩ := hW_rank.1
  have hdir_le : Module.rank ℂ W.direction ≤ 1 := hW_rank.2
  have hdir_fin : Module.Finite ℂ W.direction :=
    Module.rank_lt_aleph0_iff.mp (hdir_le.trans_lt (Cardinal.natCast_lt_aleph0 (n := 1)))
  have hex_w : ∃ w : E, ‖w‖ = 1 ∧ ∀ v ∈ W.direction, ∃ β : ℂ, v = β • w := by
    by_cases hbot : W.direction = ⊥
    · refine ⟨e₁, he₁, fun v hv ↦ ⟨0, ?_⟩⟩
      rw [hbot, Submodule.mem_bot] at hv
      simp [hv]
    · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hpos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      let w : E := (‖v₀‖⁻¹ : ℂ) • v₀
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      have hw_mem : w ∈ W.direction := W.direction.smul_mem _ hv₀_mem
      have hspan : W.direction = Submodule.span ℂ {w} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
        have hfinrank : Module.finrank ℂ W.direction = 1 := by
          have hle : Module.finrank ℂ W.direction ≤ 1 :=
            Nat.cast_le.mp ((Module.finrank_eq_rank ℂ W.direction).trans_le hdir_le)
          have : Nontrivial W.direction := ⟨⟨⟨v₀, hv₀_mem⟩, 0, by simpa using hv₀_ne⟩⟩
          have hge : 0 < Module.finrank ℂ W.direction := Module.finrank_pos
          omega
        have hspan1 : Submodule.span ℂ {w} ≤ W.direction :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)
        have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
        have hfr1 : Module.finrank ℂ (Submodule.span ℂ {w}) = 1 := finrank_span_singleton hw_ne
        exact (Submodule.eq_of_le_of_finrank_eq hspan1 (by rw [hfr1, hfinrank])).ge
      refine ⟨w, hw_norm, fun v hv ↦ ?_⟩
      rw [hspan, Submodule.mem_span_singleton] at hv
      obtain ⟨β, rfl⟩ := hv
      exact ⟨β, rfl⟩
  obtain ⟨w, hw_norm, hw_span⟩ := hex_w
  have happrox : ∀ y ∈ ({y₁, y₂, y₃} : Set E), ∃ β : ℂ, ‖y - (c₀ + β • w)‖ < ε' := by
    intro y hy
    have hbdd_W := bddAbove_image_infDist_of_isBounded hbdd (W : Set E)
    have hinf_lt : Metric.infDist y (W : Set E) < ε' :=
      (infDist_le_worstSetApproxError hbdd_W hy).trans_lt hε'_gt
    obtain ⟨p, hpW, hp_lt⟩ := (Metric.infDist_lt_iff ⟨c₀, hc₀⟩).mp hinf_lt
    have hpdir : p - c₀ ∈ W.direction := AffineSubspace.vsub_mem_direction hpW hc₀
    obtain ⟨β, hβ⟩ := hw_span (p - c₀) hpdir
    refine ⟨β, ?_⟩
    have hp_eq : p = c₀ + β • w := by rw [← hβ]; abel
    rwa [← hp_eq, ← dist_eq_norm]
  obtain ⟨β₁, hβ₁⟩ := happrox y₁ (by simp)
  obtain ⟨β₂, hβ₂⟩ := happrox y₂ (by simp)
  obtain ⟨β₃, hβ₃⟩ := happrox y₃ (by simp)
  have h13 : ‖v₁ - (β₁ - β₃) • w‖ < 2 * ε' := by
    have heq : v₁ - (β₁ - β₃) • w = (y₁ - (c₀ + β₁ • w)) - (y₃ - (c₀ + β₃ • w)) := by
      rw [← hv₁, sub_smul]; abel
    rw [heq]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hβ₁ hβ₃).trans_eq (by ring))
  have h123 : ‖v₂ - (β₁ + β₃ - (2 : ℂ) * β₂) • w‖ < 4 * ε' := by
    have heq : v₂ - (β₁ + β₃ - (2 : ℂ) * β₂) • w =
        (y₁ - (c₀ + β₁ • w)) + (y₃ - (c₀ + β₃ • w)) - (2 : ℂ) • (y₂ - (c₀ + β₂ • w)) := by
      rw [← hv₂]; module
    rw [heq]
    have htri1 : ‖(y₁ - (c₀ + β₁ • w)) + (y₃ - (c₀ + β₃ • w)) -
          (2 : ℂ) • (y₂ - (c₀ + β₂ • w))‖ ≤
        ‖y₁ - (c₀ + β₁ • w)‖ + ‖y₃ - (c₀ + β₃ • w)‖ +
          ‖(2 : ℂ) • (y₂ - (c₀ + β₂ • w))‖ := by
      calc
        _ ≤ ‖(y₁ - (c₀ + β₁ • w)) + (y₃ - (c₀ + β₃ • w))‖ +
            ‖(2 : ℂ) • (y₂ - (c₀ + β₂ • w))‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    have h2n : ‖(2 : ℂ) • (y₂ - (c₀ + β₂ • w))‖ = 2 * ‖y₂ - (c₀ + β₂ • w)‖ := by
      rw [norm_smul, Complex.norm_ofNat]
    linarith
  have hbes := bessel_two_orthonormal he₁ he₂ horth w
  rw [hw_norm, one_pow] at hbes
  have hcases : ‖⟪e₁, w⟫_ℂ‖ ^ 2 ≤ 1 / 2 ∨ ‖⟪e₂, w⟫_ℂ‖ ^ 2 ≤ 1 / 2 := by
    by_contra hnot
    push Not at hnot
    linarith
  have hlower : ∀ {e z : E} {α η : ℝ} (he : ‖e‖ = 1) (hα : 0 ≤ α)
      (hη : ‖z - (α : ℂ) • e‖ ≤ η) (hew : ‖⟪e, w⟫_ℂ‖ ^ 2 ≤ 1 / 2) (β : ℂ),
      (1 / 2 : ℝ) * α - η ≤ ‖z - β • w‖ := by
    intro e z α η he hα hη hew β
    have hproj := norm_sub_smul_sq_ge hw_norm ((α : ℂ) • e) β
    have hinner : ‖⟪w, (α : ℂ) • e⟫_ℂ‖ ^ 2 ≤ (1 / 2 : ℝ) * α ^ 2 := by
      have hsymm : ‖⟪w, e⟫_ℂ‖ = ‖⟪e, w⟫_ℂ‖ := by
        rw [← inner_conj_symm w e, RCLike.norm_conj]
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα, mul_pow, hsymm]
      nlinarith [sq_nonneg α]
    have he_norm : ‖(α : ℂ) • e‖ ^ 2 = α ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα, he, mul_one]
    have hsq_ge : ((1 / 2 : ℝ) * α) ^ 2 ≤ ‖(α : ℂ) • e - β • w‖ ^ 2 := by
      nlinarith [sq_nonneg α]
    have hmain : (1 / 2 : ℝ) * α ≤ ‖(α : ℂ) • e - β • w‖ := by
      nlinarith [norm_nonneg ((α : ℂ) • e - β • w)]
    have htri : ‖(α : ℂ) • e - β • w‖ ≤ ‖z - β • w‖ + ‖z - (α : ℂ) • e‖ := by
      calc
        ‖(α : ℂ) • e - β • w‖ = ‖(z - β • w) - (z - (α : ℂ) • e)‖ := by abel_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  rcases hcases with hc1 | hc2
  · have hlb := hlower he₁ hα₁ hη₁ hc1 (β₁ - β₃)
    linarith
  · have hlb := hlower he₂ hα₂ hη₂ hc2 (β₁ + β₃ - (2 : ℂ) * β₂)
    linarith

private lemma tsum_shift_two {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → E) (hf : Summable f) :
    ∑' k : ℕ, f (k + 1) = f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
  have hf1 : Summable fun k : ℕ ↦ f (k + 1) := hf.comp_injective (add_left_injective 1)
  have hf2 : Summable fun k : ℕ ↦ f (k + 2) := hf.comp_injective (add_left_injective 2)
  rw [hf1.tsum_eq_zero_add, zero_add]
  have h12 : (fun k : ℕ ↦ f (k + 1 + 1)) = fun k : ℕ ↦ f (k + 2) := by
    funext k; rw [Nat.add_assoc]
  rw [h12, hf2.tsum_eq_zero_add, zero_add]
  have h23 : (fun k : ℕ ↦ f (k + 1 + 2)) = fun k : ℕ ↦ f (k + 3) := by
    funext k; rw [Nat.add_assoc]
  rw [h23, add_assoc]

private lemma errataN1_tail_bound {T : ℝ} (hT_pos : 0 < T) (hsqrtT : Real.sqrt T = 1 / 10 ^ 22)
    {w : ℝ → ℝ} (hw_mem : MemLp w 2 (volume.restrict (Set.Ioo 0 T)))
    (hw : eLpNorm w 2 (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal 1) :
    ‖∑' k : ℕ, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 w (k + 3) T‖ ≤
      10 ^ 6 * T * Real.sqrt T := by
  have hw_toReal : (eLpNorm w 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
  have hterm_le : ∀ k : ℕ,
      ‖volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 w (k + 3) T‖ ≤
        (40 * Real.sqrt T) ^ (k + 3) := by
    intro k
    have h := norm_volterraTerm_le_pow (S := schrodingerGroup.toSemigroup) (B := errataN1CtrlR)
      schrodingerGroup_hasGrowthBound errataN1Phi0 hw_mem (k + 3) ⟨hT_pos.le, le_rfl⟩
    rw [zero_mul, Real.exp_zero, one_mul, norm_errataN1Phi0, one_mul, one_mul, one_mul] at h
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ (k + 3))
    calc
      ‖errataN1CtrlR‖ * Real.sqrt T * (eLpNorm w 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤
          (40 * Real.sqrt T) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right norm_errataN1CtrlR_le (Real.sqrt_nonneg T))
          hw_toReal ENNReal.toReal_nonneg (by positivity)
      _ = 40 * Real.sqrt T := mul_one _
  have hq_nn : 0 ≤ 40 * Real.sqrt T := by positivity
  have hq_lt : 40 * Real.sqrt T < 1 := by rw [hsqrtT]; norm_num
  have hgeom : Summable fun k : ℕ ↦ (40 * Real.sqrt T) ^ (k + 3) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).comp_injective (add_left_injective 3)
  have hgeom_eq :
      (∑' k : ℕ, (40 * Real.sqrt T) ^ (k + 3)) =
        (40 * Real.sqrt T) ^ 3 / (1 - 40 * Real.sqrt T) := by
    have hshift : (fun k : ℕ ↦ (40 * Real.sqrt T) ^ (k + 3)) =
        fun k : ℕ ↦ (40 * Real.sqrt T) ^ 3 * (40 * Real.sqrt T) ^ k := by ext k; ring
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]; ring
  calc
    ‖∑' k : ℕ, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 w
        (k + 3) T‖ ≤
        ∑' k : ℕ, ‖volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 w
          (k + 3) T‖ :=
      norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom)
    _ ≤ ∑' k : ℕ, (40 * Real.sqrt T) ^ (k + 3) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom).tsum_le_tsum
        hterm_le hgeom
    _ = (40 * Real.sqrt T) ^ 3 / (1 - 40 * Real.sqrt T) := hgeom_eq
    _ ≤ 10 ^ 6 * T * Real.sqrt T := by
      have hsqT : (Real.sqrt T) ^ 3 = T * Real.sqrt T := by
        rw [pow_succ, Real.sq_sqrt hT_pos.le]
      have hden : 1 / 2 < 1 - 40 * Real.sqrt T := by rw [hsqrtT]; norm_num
      rw [mul_pow, hsqT]
      calc
        40 ^ 3 * (T * Real.sqrt T) / (1 - 40 * Real.sqrt T) ≤
            40 ^ 3 * (T * Real.sqrt T) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden.le
        _ ≤ 10 ^ 6 * T * Real.sqrt T := by nlinarith [hT_pos, Real.sqrt_nonneg T]

private lemma errataN1_v1_approx {T : ℝ} (hT_pos : 0 < T) (hsqrtT : Real.sqrt T = 1 / 10 ^ 22) :
    ‖volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0
        (fun _ ↦ 1 / Real.sqrt T) 1 T -
      Real.sqrt T • errataN1CtrlR errataN1Phi0‖ ≤ T := by
  let uPlus : ℝ → ℝ := fun _ ↦ 1 / Real.sqrt T
  obtain ⟨hφ0_dom, hAφ0⟩ := errataN1Phi0_domain_and_bound
  obtain ⟨hBφ0_dom, hABφ0⟩ := errataN1Ctrl_phi0_domain_and_bound
  have hS_op : ∀ {s : ℝ}, 0 ≤ s → ∀ φ : SchrodingerState,
      schrodingerGroup.toSemigroup.realOperator s φ = schrodingerGroup s φ := fun {s} hs φ ↦ by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      schrodingerGroup.toSemigroup_apply, Real.coe_toNNReal s hs]
  rw [volterraTerm_one]
  have hsmul : Real.sqrt T • errataN1CtrlR errataN1Phi0 =
      (1 / Real.sqrt T) • ∫ _ in (0 : ℝ)..T, errataN1CtrlR errataN1Phi0 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, one_div_mul_eq_div, Real.div_sqrt]
  have hint_eq : (∫ σ in (0 : ℝ)..T,
      uPlus σ • schrodingerGroup.toSemigroup.realOperator (T - σ)
        (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator σ errataN1Phi0))) =
      (1 / Real.sqrt T) • ∫ σ in (0 : ℝ)..T,
        schrodingerGroup.toSemigroup.realOperator (T - σ)
          (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator σ errataN1Phi0)) := by
    simp only [uPlus]; rw [intervalIntegral.integral_smul]
  change ‖(∫ σ in (0 : ℝ)..T,
      uPlus σ • schrodingerGroup.toSemigroup.realOperator (T - σ)
        (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator σ errataN1Phi0))) -
      Real.sqrt T • errataN1CtrlR errataN1Phi0‖ ≤ T
  rw [hint_eq, hsmul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hcont : Continuous fun σ : ℝ ↦ schrodingerGroup.toSemigroup.realOperator (T - σ)
      (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator σ errataN1Phi0)) := by
    change Continuous fun σ : ℝ ↦
      volterraKernel schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 1 T (fun _ ↦ σ)
    exact (continuous_volterraKernel _ _ _ 1).comp
      (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))
  rw [← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 T)
    (continuous_const.intervalIntegrable 0 T)]
  have hpt : ∀ σ ∈ Set.uIoc (0 : ℝ) T,
      ‖schrodingerGroup.toSemigroup.realOperator (T - σ)
          (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator σ errataN1Phi0)) -
        errataN1CtrlR errataN1Phi0‖ ≤ 41 * 10 ^ 18 * T := by
    intro σ hσ
    rw [Set.uIoc_of_le hT_pos.le] at hσ
    rw [hS_op (sub_nonneg.mpr hσ.2), hS_op hσ.1.le]
    have hsplit :
        schrodingerGroup (T - σ) (errataN1CtrlR (schrodingerGroup σ errataN1Phi0)) -
          errataN1CtrlR errataN1Phi0 =
        (schrodingerGroup (T - σ) (errataN1CtrlR errataN1Phi0) - errataN1CtrlR errataN1Phi0) +
          schrodingerGroup (T - σ)
            (errataN1CtrlR (schrodingerGroup σ errataN1Phi0 - errataN1Phi0)) := by
      simp only [ContinuousLinearMap.map_sub]; abel
    rw [hsplit]
    have h1 := norm_schrodingerGroup_sub_le hBφ0_dom (sub_nonneg.mpr hσ.2)
    have h2 : ‖schrodingerGroup (T - σ)
        (errataN1CtrlR (schrodingerGroup σ errataN1Phi0 - errataN1Phi0))‖ ≤
        40 * (T * 10 ^ 18) := by
      rw [schrodingerGroup_apply, norm_schrodingerUnitary_apply]
      have hB := (errataN1CtrlR.le_opNorm (schrodingerGroup σ errataN1Phi0 - errataN1Phi0)).trans
        (mul_le_mul_of_nonneg_left (norm_schrodingerGroup_sub_le hφ0_dom hσ.1.le)
          (norm_nonneg _))
      have hB' : 40 * (σ * ‖schrodingerDiffOp ⟨errataN1Phi0, hφ0_dom⟩‖) ≤ 40 * (T * 10 ^ 18) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hσ.2 hAφ0 (norm_nonneg _) hT_pos.le) (by norm_num)
      exact hB.trans (by
        calc
          ‖errataN1CtrlR‖ * (σ * ‖schrodingerDiffOp ⟨errataN1Phi0, hφ0_dom⟩‖) ≤
              40 * (σ * ‖schrodingerDiffOp ⟨errataN1Phi0, hφ0_dom⟩‖) :=
            mul_le_mul_of_nonneg_right norm_errataN1CtrlR_le (mul_nonneg hσ.1.le (norm_nonneg _))
          _ ≤ 40 * (T * 10 ^ 18) := hB')
    have h1' : (T - σ) * ‖schrodingerDiffOp ⟨errataN1CtrlR errataN1Phi0, hBφ0_dom⟩‖ ≤
        T * 10 ^ 18 :=
      mul_le_mul (sub_le_self T hσ.1.le) hABφ0 (norm_nonneg _) hT_pos.le
    calc
      ‖(schrodingerGroup (T - σ) (errataN1CtrlR errataN1Phi0) - errataN1CtrlR errataN1Phi0) +
          schrodingerGroup (T - σ)
            (errataN1CtrlR (schrodingerGroup σ errataN1Phi0 - errataN1Phi0))‖ ≤
          ‖schrodingerGroup (T - σ) (errataN1CtrlR errataN1Phi0) - errataN1CtrlR errataN1Phi0‖ +
            ‖schrodingerGroup (T - σ)
              (errataN1CtrlR (schrodingerGroup σ errataN1Phi0 - errataN1Phi0))‖ :=
        norm_add_le _ _
      _ ≤ (T - σ) * ‖schrodingerDiffOp ⟨errataN1CtrlR errataN1Phi0, hBφ0_dom⟩‖ +
            40 * (T * 10 ^ 18) := add_le_add h1 h2
      _ ≤ T * 10 ^ 18 + 40 * (T * 10 ^ 18) := add_le_add h1' le_rfl
      _ = 41 * 10 ^ 18 * T := by ring
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg hT_pos.le] at hint_norm
  calc
    (1 / Real.sqrt T) * _ ≤ (1 / Real.sqrt T) * (41 * 10 ^ 18 * T * T) :=
      mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = 41 * 10 ^ 18 * Real.sqrt T * T := by
      have hne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
      have hdiv : T / Real.sqrt T = Real.sqrt T := by
        rw [div_eq_iff hne, Real.mul_self_sqrt hT_pos.le]
      calc
        (1 / Real.sqrt T) * (41 * 10 ^ 18 * T * T) =
            41 * 10 ^ 18 * (T / Real.sqrt T) * T := by ring
        _ = 41 * 10 ^ 18 * Real.sqrt T * T := by rw [hdiv]
    _ ≤ T := by
      have h41 : 41 * 10 ^ 18 * Real.sqrt T ≤ 1 := by rw [hsqrtT]; norm_num
      nlinarith [hT_pos]

private lemma errataN1_v2_approx {T : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ 1 / 10 ^ 40) :
    ‖volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0
        (fun _ ↦ 1 / Real.sqrt T) 2 T -
      (T / 2) • errataN1CtrlR (errataN1CtrlR errataN1Phi0)‖ ≤ T / 100 := by
  let uPlus : ℝ → ℝ := fun _ ↦ 1 / Real.sqrt T
  let ψ2 := errataN1CtrlR (errataN1CtrlR errataN1Phi0)
  obtain ⟨hφ0_dom, hAφ0⟩ := errataN1Phi0_domain_and_bound
  obtain ⟨hBφ0_dom, hABφ0⟩ := errataN1Ctrl_phi0_domain_and_bound
  obtain ⟨hB2φ0_dom, hAB2φ0⟩ := errataN1Ctrl2_phi0_domain_and_bound
  have hS_op : ∀ {s : ℝ}, 0 ≤ s → ∀ φ : SchrodingerState,
      schrodingerGroup.toSemigroup.realOperator s φ = schrodingerGroup s φ := fun {s} hs φ ↦ by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      schrodingerGroup.toSemigroup_apply, Real.coe_toNNReal s hs]
  let F : ℝ → ℝ → SchrodingerState := fun s₁ s₀ ↦
    schrodingerGroup.toSemigroup.realOperator (T - s₁)
      (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator (s₁ - s₀)
        (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator s₀ errataN1Phi0))))
  have hF_cont : Continuous (Function.uncurry F) := by
    have hk : Function.uncurry F = fun p : ℝ × ℝ ↦
        volterraKernel schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 2 T
          (fun i ↦ if i = 0 then p.2 else p.1) := by
      ext ⟨s₁, s₀⟩
      rfl
    rw [hk]
    let g : ℝ × ℝ → ℝ × (ℕ → ℝ) := fun p ↦ (T, fun i ↦ if i = 0 then p.2 else p.1)
    have hg : Continuous g := by
      refine continuous_const.prodMk (continuous_pi fun i ↦ ?_)
      by_cases hi : i = 0
      · simpa [hi] using continuous_snd
      · simpa [hi] using continuous_fst
    exact (continuous_volterraKernel schrodingerGroup.toSemigroup errataN1CtrlR
      errataN1Phi0 2).comp hg
  have hV2_eq : volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 2 T =
      (1 / T) • ∫ s₁ in (0 : ℝ)..T, ∫ s₀ in (0 : ℝ)..s₁, F s₁ s₀ := by
    simp only [volterraTerm_def, simplexIntegral_succ, simplexIntegral_zero,
      Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      volterraKernel_succ,
      Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    have hprod : (1 / Real.sqrt T) * (1 / Real.sqrt T) = 1 / T := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hT_pos.le]
    have hint_in : ∀ s₁ : ℝ,
        (∫ s₀ in (0 : ℝ)..s₁, (uPlus s₀ * uPlus s₁) • F s₁ s₀) =
          (1 / T) • ∫ s₀ in (0 : ℝ)..s₁, F s₁ s₀ := by
      intro s₁
      have hconst : (fun s₀ : ℝ ↦ (uPlus s₀ * uPlus s₁) • F s₁ s₀) =
          fun s₀ ↦ (1 / T) • F s₁ s₀ := by
        funext s₀; simp only [uPlus, hprod]
      rw [hconst, intervalIntegral.integral_smul]
    have houter : (∫ s₁ in (0 : ℝ)..T, ∫ s₀ in (0 : ℝ)..s₁, (uPlus s₀ * uPlus s₁) • F s₁ s₀) =
        (1 / T) • ∫ s₁ in (0 : ℝ)..T, ∫ s₀ in (0 : ℝ)..s₁, F s₁ s₀ := by
      simp_rw [hint_in]
      exact intervalIntegral.integral_smul (1 / T) _
    exact houter
  have hconst_int : (T / 2) • ψ2 =
      (1 / T) • ∫ s₁ in (0 : ℝ)..T, ∫ _ in (0 : ℝ)..s₁, ψ2 := by
    have h1 : ∀ s₁ : ℝ, (∫ _ in (0 : ℝ)..s₁, ψ2) = s₁ • ψ2 := by
      intro s₁; rw [intervalIntegral.integral_const, sub_zero]
    simp_rw [h1, intervalIntegral.integral_smul_const, integral_id]
    rw [zero_pow (by norm_num), sub_zero, smul_smul]
    congr 1
    field_simp [hT_pos.ne']
  have hint_in_norm : ∀ s₁ ∈ Set.Icc (0 : ℝ) T,
      ‖(∫ s₀ in (0 : ℝ)..s₁, F s₁ s₀) - ∫ _ in (0 : ℝ)..s₁, ψ2‖ ≤
        (2000 * 10 ^ 18 * T) * s₁ := by
    intro s₁ hs₁
    have hc1 : IntervalIntegrable (fun s₀ ↦ F s₁ s₀) volume 0 s₁ :=
      (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 s₁
    rw [← intervalIntegral.integral_sub hc1 (continuous_const.intervalIntegrable 0 s₁)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s₀ hs₀ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hs₁.1])
    rw [Set.uIoc_of_le hs₁.1] at hs₀
    rw [show F s₁ s₀ = schrodingerGroup.toSemigroup.realOperator (T - s₁)
        (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator (s₁ - s₀)
          (errataN1CtrlR (schrodingerGroup.toSemigroup.realOperator s₀ errataN1Phi0)))) from rfl,
      hS_op (sub_nonneg.mpr hs₁.2), hS_op (sub_nonneg.mpr hs₀.2), hS_op hs₀.1.le]
    have hsplit :
        schrodingerGroup (T - s₁) (errataN1CtrlR (schrodingerGroup (s₁ - s₀)
            (errataN1CtrlR (schrodingerGroup s₀ errataN1Phi0)))) - ψ2 =
          (schrodingerGroup (T - s₁) ψ2 - ψ2) +
          schrodingerGroup (T - s₁) (errataN1CtrlR
            (schrodingerGroup (s₁ - s₀) (errataN1CtrlR errataN1Phi0) -
              errataN1CtrlR errataN1Phi0)) +
          schrodingerGroup (T - s₁) (errataN1CtrlR (schrodingerGroup (s₁ - s₀)
            (errataN1CtrlR (schrodingerGroup s₀ errataN1Phi0 - errataN1Phi0)))) := by
      dsimp [ψ2]
      simp only [ContinuousLinearMap.map_sub]
      abel
    rw [hsplit]
    have ht1 := norm_schrodingerGroup_sub_le hB2φ0_dom (sub_nonneg.mpr hs₁.2)
    have ht2 : ‖schrodingerGroup (T - s₁) (errataN1CtrlR
        (schrodingerGroup (s₁ - s₀) (errataN1CtrlR errataN1Phi0) -
          errataN1CtrlR errataN1Phi0))‖ ≤ 40 * (T * 10 ^ 18) := by
      rw [schrodingerGroup_apply, norm_schrodingerUnitary_apply]
      have hB := (errataN1CtrlR.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_schrodingerGroup_sub_le hBφ0_dom (sub_nonneg.mpr hs₀.2)) (norm_nonneg _))
      have hle1 : 40 * ((s₁ - s₀) * ‖schrodingerDiffOp ⟨errataN1CtrlR errataN1Phi0, hBφ0_dom⟩‖) ≤
          40 * (T * 10 ^ 18) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith [hs₀.1, hs₁.2]) hABφ0 (norm_nonneg _) hT_pos.le) (by norm_num)
      exact hB.trans (le_trans (mul_le_mul_of_nonneg_right norm_errataN1CtrlR_le
        (mul_nonneg (sub_nonneg.mpr hs₀.2) (norm_nonneg _))) hle1)
    have ht3 : ‖schrodingerGroup (T - s₁) (errataN1CtrlR (schrodingerGroup (s₁ - s₀)
        (errataN1CtrlR (schrodingerGroup s₀ errataN1Phi0 - errataN1Phi0))))‖ ≤
        40 * 40 * (T * 10 ^ 18) := by
      rw [schrodingerGroup_apply, norm_schrodingerUnitary_apply]
      have hstep1 := norm_schrodingerGroup_sub_le hφ0_dom hs₀.1.le
      have hstep2 := (errataN1CtrlR.le_opNorm
        (schrodingerGroup s₀ errataN1Phi0 - errataN1Phi0)).trans
        (mul_le_mul_of_nonneg_left hstep1 (norm_nonneg _))
      have hstep3 : ‖schrodingerGroup (s₁ - s₀) (errataN1CtrlR
          (schrodingerGroup s₀ errataN1Phi0 - errataN1Phi0))‖ ≤
          40 * (s₀ * ‖schrodingerDiffOp ⟨errataN1Phi0, hφ0_dom⟩‖) := by
        rw [schrodingerGroup_apply, norm_schrodingerUnitary_apply]
        exact hstep2.trans (mul_le_mul_of_nonneg_right norm_errataN1CtrlR_le
          (mul_nonneg hs₀.1.le (norm_nonneg _)))
      have hstep4 := (errataN1CtrlR.le_opNorm
        (schrodingerGroup (s₁ - s₀) (errataN1CtrlR
          (schrodingerGroup s₀ errataN1Phi0 - errataN1Phi0)))).trans
        (mul_le_mul_of_nonneg_left hstep3 (norm_nonneg _))
      have hstep5 := hstep4.trans (mul_le_mul_of_nonneg_right norm_errataN1CtrlR_le
        (mul_nonneg (by positivity) (mul_nonneg hs₀.1.le (norm_nonneg _))))
      have hs0T : s₀ ≤ T := hs₀.2.trans hs₁.2
      have hle2 : 40 * (40 * (s₀ * ‖schrodingerDiffOp ⟨errataN1Phi0, hφ0_dom⟩‖)) ≤
          40 * 40 * (T * 10 ^ 18) := by
        rw [mul_assoc (40 : ℝ) 40]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hs0T hAφ0 (norm_nonneg _) hT_pos.le) (by norm_num)) (by norm_num)
      exact hstep5.trans hle2
    have ht1' : ‖schrodingerGroup (T - s₁) ψ2 - ψ2‖ ≤ T * 10 ^ 18 :=
      ht1.trans (mul_le_mul (sub_le_self T hs₁.1) hAB2φ0 (norm_nonneg _) hT_pos.le)
    calc
      ‖(schrodingerGroup (T - s₁) ψ2 - ψ2) + _ + _‖ ≤
          ‖schrodingerGroup (T - s₁) ψ2 - ψ2‖ + ‖_‖ + ‖_‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ T * 10 ^ 18 + 40 * (T * 10 ^ 18) + 40 * 40 * (T * 10 ^ 18) :=
        add_le_add (add_le_add ht1' ht2) ht3
      _ ≤ 2000 * 10 ^ 18 * T := by linarith
  have hint_out1 : IntervalIntegrable (fun s₁ ↦ ∫ s₀ in (0 : ℝ)..s₁, F s₁ s₀) volume 0 T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF_cont
      continuous_id).intervalIntegrable 0 T
  have hint_out2 : IntervalIntegrable (fun s₁ : ℝ ↦ ∫ _ in (0 : ℝ)..s₁, ψ2) volume 0 T := by
    have h1 : (fun s₁ : ℝ ↦ ∫ _ in (0 : ℝ)..s₁, ψ2) = fun s₁ ↦ s₁ • ψ2 := by
      ext s₁; rw [intervalIntegral.integral_const, sub_zero]
    rw [h1]
    exact (continuous_id.smul continuous_const).intervalIntegrable 0 T
  change ‖volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 2 T -
      (T / 2) • ψ2‖ ≤ T / 100
  rw [hV2_eq, hconst_int, ← smul_sub, ← intervalIntegral.integral_sub hint_out1 hint_out2,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have houter_bnd :
      ‖∫ s₁ in (0 : ℝ)..T, ((∫ s₀ in (0 : ℝ)..s₁, F s₁ s₀) - ∫ _ in (0 : ℝ)..s₁, ψ2)‖ ≤
        (2000 * 10 ^ 18 * T * T) * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s₁ hs₁ ↦ by
      rw [Set.uIoc_of_le hT_pos.le] at hs₁
      exact (hint_in_norm s₁ ⟨hs₁.1.le, hs₁.2⟩).trans
        (mul_le_mul_of_nonneg_left hs₁.2 (by positivity : 0 ≤ 2000 * 10 ^ 18 * T))
  rw [sub_zero, abs_of_nonneg hT_pos.le] at houter_bnd
  calc
    (1 / T) * ‖∫ s₁ in (0 : ℝ)..T, ((∫ s₀ in (0 : ℝ)..s₁, F s₁ s₀) - ∫ _ in (0 : ℝ)..s₁, ψ2)‖ ≤
        (1 / T) * ((2000 * 10 ^ 18 * T * T) * T) :=
      mul_le_mul_of_nonneg_left houter_bnd (by positivity)
    _ = 2000 * 10 ^ 18 * T ^ 2 := by field_simp [hT_pos.ne']
    _ ≤ T / 100 := by
      have h2000 : 2000 * 10 ^ 18 * T ≤ 1 / 100 := by linarith [hT_le]
      nlinarith [hT_pos]

/-- **Counterexample to Corollary 2 (`dn_schrodinger`, lines 657–664) with $\|\mu\|_{L^2(0, 1)}$ at
the positive index `n = 1` ($\in \mathbb{N} = \{1, 2, \dots\}$)**:
for smooth two-bump data $\phi_0 \in D(A) = H^2((0, 1); \mathbb{C}) \cap H^1_0((0, 1); \mathbb{C})$
with $\|\phi_0\|_H = 1$, smooth $\mu \in C^2(\mathbb{R})$ vanishing at $0, 1$ with
$\|\mu\|_{L^2(0, 1)} \le 4/5 < 1$, horizon $T = 10^{-44}$, and rank-$1$ control set
$K = \{u_+, 0, -u_+\} \subseteq L^2(0, T)$ ($d_1(K)_{L^2(0, T)} = 0$, $r = 1$), we have
$T < 1/(\|\mu\|_{L^2}^2 r^2)$ (in fact $T < 1/(\|B\|^2 r^2)$ as well), yet both the complex and
real affine Kolmogorov $1$-widths of $\mathcal{R}_T(\phi_0)$ strictly exceed the Eq. (6.3) bound
evaluated with $\|\mu\|_{L^2(0, 1)}$ in place of $\|B\| = \|\mu\|_{L^\infty(0, 1)}$. -/
theorem corollary2_dn_schrodinger_false_with_L2Norm_one :
    let T : ℝ := (1 : ℝ) / 10 ^ 44
    let r : ℝ := 1
    let μNorm : ℝ := ‖memLp_errataN1Mu_two.toLp errataN1Mu‖
    let uPlusLp : Lp ℝ 2 (volume.restrict (Set.Ioo 0 T)) :=
      Lp.const 2 (volume.restrict (Set.Ioo 0 T)) (1 / Real.sqrt T)
    let K : Set (Lp ℝ 2 (volume.restrict (Set.Ioo 0 T))) := {uPlusLp, 0, -uPlusLp}
    let RSet : Set SchrodingerState :=
      bilinearReachableSet schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 T K
    μNorm < 1 ∧ ‖errataN1Phi0‖ = 1 ∧ IsSchrodingerDomain errataN1Phi0 ∧
      K.Nonempty ∧ (∀ u ∈ K, ‖u‖ ≤ r) ∧ affineKolmogorovWidth ℝ K 1 = 0 ∧
      T < 1 / (μNorm ^ 2 * r ^ 2) ∧
      μNorm * ‖errataN1Phi0‖ * Real.sqrt T * affineKolmogorovWidth ℝ K 1 +
        (μNorm ^ 2 * ‖errataN1Phi0‖ * T * r ^ 2) /
          (1 - μNorm * Real.sqrt T * r) <
        affineKolmogorovWidth ℂ RSet 1 ∧
      μNorm * ‖errataN1Phi0‖ * Real.sqrt T * affineKolmogorovWidth ℝ K 1 +
        (μNorm ^ 2 * ‖errataN1Phi0‖ * T * r ^ 2) /
          (1 - μNorm * Real.sqrt T * r) <
        affineKolmogorovWidth ℝ RSet 1 := by
  intro T r μNorm uPlusLp K RSet
  have hT_pos : 0 < T := by norm_num [T]
  have hsqrtT : Real.sqrt T = 1 / 10 ^ 22 := by
    have : T = ((1 : ℝ) / 10 ^ 22) ^ 2 := by norm_num [T]
    rw [this, Real.sqrt_sq (by norm_num)]
  have hfin : Fact (volume.restrict (Set.Ioo 0 T) Set.univ < ⊤) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  have huPlus_norm : ‖uPlusLp‖ = 1 := by
    have hsq : ‖uPlusLp‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun t ↦ inner ℝ ((uPlusLp : ℝ → ℝ) t) ((uPlusLp : ℝ → ℝ) t)) =ᵐ[
          volume.restrict (Set.Ioo 0 T)] fun _ ↦ (1 / Real.sqrt T) ^ 2 := by
        filter_upwards [Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo 0 T))
          (1 / Real.sqrt T)] with t ht
        dsimp only [uPlusLp]
        rw [ht]
        simp [sq, abs_of_nonneg (Real.sqrt_nonneg T)]
      rw [integral_congr_ae hae, MeasureTheory.integral_const]
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT_pos.le, smul_eq_mul,
        Real.sq_sqrt hT_pos.le, mul_inv_cancel₀ hT_pos.ne']
    nlinarith [norm_nonneg uPlusLp]
  have hK_ne : K.Nonempty := ⟨uPlusLp, by simp [K]⟩
  have hKr : ∀ u ∈ K, ‖u‖ ≤ r := by
    rintro u (rfl | rfl | rfl)
    · rw [huPlus_norm]
    · simp [r]
    · rw [norm_neg, huPlus_norm]
  have hdK : affineKolmogorovWidth ℝ K 1 = 0 := by
    let V : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo 0 T))) := Submodule.span ℝ {uPlusLp}
    have hK_sub : K ⊆ (V.toAffineSubspace : Set _) := by
      rintro u (rfl | rfl | rfl)
      · exact Submodule.subset_span (Set.mem_singleton uPlusLp)
      · exact V.zero_mem
      · exact V.neg_mem (Submodule.subset_span (Set.mem_singleton uPlusLp))
    have hV_rank : IsAffineSubspaceOfRankLe ℝ _ 1 V.toAffineSubspace := by
      refine ⟨⟨0, V.zero_mem⟩, ?_⟩
      rw [Submodule.toAffineSubspace_direction]
      exact (rank_span_le {uPlusLp}).trans (by simp)
    exact affineKolmogorovWidth_eq_zero_of_subset_affineSubspace hV_rank hK_sub
  have hμ_bounds := norm_errataN1Mu_L2_lt_one
  have hμ_lt : μNorm < 1 := hμ_bounds.2.trans_lt (by norm_num)
  have hμ_pos : 0 < μNorm := hμ_bounds.1
  have hφ0_dom : IsSchrodingerDomain errataN1Phi0 := errataN1Phi0_domain_and_bound.1
  have hsmall_L2 : T < 1 / (μNorm ^ 2 * r ^ 2) := by
    have hsq_lt : μNorm ^ 2 * r ^ 2 < 1 := by
      nlinarith only [sq_nonneg μNorm, hμ_lt, hμ_pos]
    have hden_pos : 0 < μNorm ^ 2 * r ^ 2 := by positivity
    have hT_le : T ≤ 1 := by norm_num [T]
    rw [lt_div_iff₀ hden_pos]
    nlinarith only [hT_pos, hT_le, hsq_lt]
  have hrhs_lt :
      μNorm * ‖errataN1Phi0‖ * Real.sqrt T * affineKolmogorovWidth ℝ K 1 +
        (μNorm ^ 2 * ‖errataN1Phi0‖ * T * r ^ 2) /
          (1 - μNorm * Real.sqrt T * r) < 2 * T := by
    dsimp only [r]
    simp only [hdK, mul_zero, zero_add, norm_errataN1Phi0, one_pow, mul_one]
    have hden : 1 / 2 < 1 - μNorm * Real.sqrt T := by
      rw [hsqrtT]
      nlinarith only [hμ_lt, hμ_pos]
    have hμ_sq : μNorm ^ 2 ≤ 1 := by nlinarith only [hμ_lt, hμ_pos]
    have hnum : μNorm ^ 2 * T ≤ T := mul_le_of_le_one_left hT_pos.le hμ_sq
    calc
      μNorm ^ 2 * T / (1 - μNorm * Real.sqrt T) ≤
          T / (1 - μNorm * Real.sqrt T) :=
        div_le_div_of_nonneg_right hnum (lt_trans (by norm_num) hden).le
      _ < T / (1 / 2) := div_lt_div_of_pos_left hT_pos (by norm_num) hden
      _ = 2 * T := by ring
  let uPlus : ℝ → ℝ := fun _ ↦ 1 / Real.sqrt T
  let uMinus : ℝ → ℝ := fun _ ↦ -(1 / Real.sqrt T)
  have huPlus_mem : MemLp uPlus 2 (volume.restrict (Set.Ioo 0 T)) := memLp_const _
  have huMinus_mem : MemLp uMinus 2 (volume.restrict (Set.Ioo 0 T)) := memLp_const _
  have huPlus_eq : uPlusLp = huPlus_mem.toLp uPlus := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo 0 T))
      (1 / Real.sqrt T), huPlus_mem.coeFn_toLp] with t h1 h2
    rw [h1, h2]; rfl
  have huMinus_eq : -uPlusLp = huMinus_mem.toLp uMinus := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_neg uPlusLp,
      Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo 0 T)) (1 / Real.sqrt T),
      huMinus_mem.coeFn_toLp] with t hneg h1 h2
    rw [hneg, Pi.neg_apply, h1, h2]; rfl
  let y1 := bilinearEndpointMap schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 T uPlusLp
  let y2 := bilinearEndpointMap schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 T 0
  let y3 :=
    bilinearEndpointMap schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 T (-uPlusLp)
  have hRSet_eq : RSet = {y1, y2, y3} := by
    ext y
    simp only [RSet, mem_bilinearReachableSet_iff, K, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, (rfl | rfl | rfl), rfl⟩
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨uPlusLp, Or.inl rfl, rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨-uPlusLp, Or.inr (Or.inr rfl), rfl⟩
  have hy1_eq : y1 = volterraTrajectory schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0
      uPlus T := by
    dsimp [y1]; rw [huPlus_eq]
    exact bilinearEndpointMap_of_memLp _ _ _ hT_pos.le huPlus_mem
  have hy3_eq : y3 = volterraTrajectory schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0
      uMinus T := by
    dsimp [y3]; rw [huMinus_eq]
    exact bilinearEndpointMap_of_memLp _ _ _ hT_pos.le huMinus_mem
  have hy2_eq : y2 = schrodingerGroup.toSemigroup.realOperator T errataN1Phi0 :=
    bilinearEndpointMap_zero_control _ _ _ hT_pos.le
  have hS_op : ∀ {s : ℝ}, 0 ≤ s → ∀ φ : SchrodingerState,
      schrodingerGroup.toSemigroup.realOperator s φ = schrodingerGroup s φ := by
    intro s hs φ
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      schrodingerGroup.toSemigroup_apply, Real.coe_toNNReal s hs]
  have hV1_anti :
      volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus 1 T =
        -volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 1 T := by
    have hfn : uMinus = (-1 : ℝ) • uPlus := by ext t; simp [uMinus, uPlus]
    rw [hfn, volterraTerm_one_smul]; simp
  have hV2_even :
      volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus 2 T =
        volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 2 T := by
    simp only [volterraTerm_def, simplexIntegral_succ, simplexIntegral_zero,
      Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    refine intervalIntegral.integral_congr fun s₁ _ ↦ intervalIntegral.integral_congr fun s₀ _ ↦ ?_
    simp [uMinus, uPlus]
  have huPlus_eLp : eLpNorm uPlus 2 (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal 1 := by
    have heq : eLpNorm uPlus 2 (volume.restrict (Set.Ioo 0 T)) = ENNReal.ofReal ‖uPlusLp‖ := by
      rw [huPlus_eq, Lp.norm_toLp, ENNReal.ofReal_toReal huPlus_mem.eLpNorm_lt_top.ne]
    rw [heq, huPlus_norm]
  have huMinus_eLp : eLpNorm uMinus 2 (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal 1 := by
    have heq : eLpNorm uMinus 2 (volume.restrict (Set.Ioo 0 T)) = ENNReal.ofReal ‖-uPlusLp‖ := by
      rw [huMinus_eq, Lp.norm_toLp, ENNReal.ofReal_toReal huMinus_mem.eLpNorm_lt_top.ne]
    rw [heq, norm_neg, huPlus_norm]
  have htail_bnd : ∀ (w : ℝ → ℝ) (hw_mem : MemLp w 2 (volume.restrict (Set.Ioo 0 T))),
      eLpNorm w 2 (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal 1 →
      ‖∑' k : ℕ, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 w (k + 3) T‖ ≤
        10 ^ 6 * T * Real.sqrt T :=
    fun _ hw_mem hw ↦ errataN1_tail_bound hT_pos hsqrtT hw_mem hw
  have hV1_approx :
      ‖volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 1 T -
        Real.sqrt T • errataN1CtrlR errataN1Phi0‖ ≤ T :=
    errataN1_v1_approx hT_pos hsqrtT
  have hV2_approx :
      ‖volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 2 T -
        (T / 2) • errataN1CtrlR (errataN1CtrlR errataN1Phi0)‖ ≤ T / 100 :=
    errataN1_v2_approx hT_pos (by norm_num [T])
  let v₁ : SchrodingerState := y1 - y3
  let v₂ : SchrodingerState := y1 + y3 - (2 : ℂ) • y2
  have hv₁_eq : v₁ =
      (2 : ℝ) • volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 1 T +
        ((∑' k : ℕ, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0
            uPlus (k + 3) T) -
          (∑' k : ℕ, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0
            uMinus (k + 3) T)) := by
    have hsum_p := (summable_norm_volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR
      errataN1Phi0 huPlus_mem ⟨hT_pos.le, le_rfl⟩).of_norm
    have hsum_m := (summable_norm_volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR
      errataN1Phi0 huMinus_mem ⟨hT_pos.le, le_rfl⟩).of_norm
    have hp := volterraTrajectory_eq_realOperator_add_tsum schrodingerGroup.toSemigroup
      errataN1CtrlR errataN1Phi0 huPlus_mem ⟨hT_pos.le, le_rfl⟩
    have hm := volterraTrajectory_eq_realOperator_add_tsum schrodingerGroup.toSemigroup
      errataN1CtrlR errataN1Phi0 huMinus_mem ⟨hT_pos.le, le_rfl⟩
    have htp := tsum_shift_two _ hsum_p
    have htm := tsum_shift_two _ hsum_m
    dsimp [v₁]
    rw [hy1_eq, hy3_eq, hp, hm, htp, htm, hV1_anti, hV2_even, two_smul]
    generalize (∑' k : ℕ,
      volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus (k + 3) T) = sp
    generalize (∑' k : ℕ,
      volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus (k + 3) T) = sm
    abel
  have hv₂_eq : v₂ =
      (2 : ℝ) • volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 2 T +
        ((∑' k : ℕ, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0
            uPlus (k + 3) T) +
          (∑' k : ℕ, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0
            uMinus (k + 3) T)) := by
    have hsum_p := (summable_norm_volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR
      errataN1Phi0 huPlus_mem ⟨hT_pos.le, le_rfl⟩).of_norm
    have hsum_m := (summable_norm_volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR
      errataN1Phi0 huMinus_mem ⟨hT_pos.le, le_rfl⟩).of_norm
    have hp := volterraTrajectory_eq_realOperator_add_tsum schrodingerGroup.toSemigroup
      errataN1CtrlR errataN1Phi0 huPlus_mem ⟨hT_pos.le, le_rfl⟩
    have hm := volterraTrajectory_eq_realOperator_add_tsum schrodingerGroup.toSemigroup
      errataN1CtrlR errataN1Phi0 huMinus_mem ⟨hT_pos.le, le_rfl⟩
    have htp := tsum_shift_two _ hsum_p
    have htm := tsum_shift_two _ hsum_m
    dsimp [v₂]
    rw [hy1_eq, hy3_eq, hy2_eq, hp, hm, htp, htm, hV1_anti, hV2_even]
    simp only [two_smul]
    generalize (∑' k : ℕ,
      volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus (k + 3) T) = sp
    generalize (∑' k : ℕ,
      volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus (k + 3) T) = sm
    abel
  let Bφ₀ := errataN1CtrlR errataN1Phi0
  let B2φ₀ := errataN1CtrlR (errataN1CtrlR errataN1Phi0)
  have hBφ₀_pos : 0 < ‖Bφ₀‖ := lt_of_lt_of_le (by norm_num) norm_errataN1Ctrl_phi0_ge
  have hB2φ₀_pos : 0 < ‖B2φ₀‖ := lt_of_lt_of_le (by norm_num) norm_errataN1Ctrl2_phi0_ge
  let e₁ : SchrodingerState := (‖Bφ₀‖⁻¹ : ℂ) • Bφ₀
  let e₂ : SchrodingerState := (‖B2φ₀‖⁻¹ : ℂ) • B2φ₀
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hBφ₀_pos.le,
      inv_mul_cancel₀ hBφ₀_pos.ne']
  have he₂ : ‖e₂‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB2φ₀_pos.le,
      inv_mul_cancel₀ hB2φ₀_pos.ne']
  have horth : ⟪e₁, e₂⟫_ℂ = 0 := by
    dsimp [e₁, e₂]
    rw [inner_smul_left, inner_smul_right, inner_errataN1Ctrl_phi0_ctrl2, mul_zero, mul_zero]
  have hcoe_smul : ∀ (c : ℝ) (x : SchrodingerState), (c : ℂ) • x = c • x :=
    fun c x ↦ by simpa [Complex.real_smul] using smul_one_smul ℂ c x
  let α₁ : ℝ := 2 * Real.sqrt T * ‖Bφ₀‖
  let α₂ : ℝ := T * ‖B2φ₀‖
  have hη₁ : ‖v₁ - (α₁ : ℂ) • e₁‖ ≤ 3 * T := by
    have hαe₁ : (α₁ : ℂ) • e₁ = (2 : ℝ) • (Real.sqrt T • Bφ₀) := by
      have hne : ‖Bφ₀‖ ≠ 0 := hBφ₀_pos.ne'
      have hneC : (‖Bφ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      calc
        (α₁ : ℂ) • e₁ = ((α₁ : ℂ) * (‖Bφ₀‖ : ℂ)⁻¹) • Bφ₀ := by
          dsimp only [e₁]; rw [smul_smul]
        _ = ((2 * Real.sqrt T : ℝ) : ℂ) • Bφ₀ := by
          congr 1
          dsimp [α₁]
          push_cast
          field_simp [hneC]
        _ = (2 * Real.sqrt T) • Bφ₀ := hcoe_smul _ _
        _ = (2 : ℝ) • (Real.sqrt T • Bφ₀) := mul_smul _ _ _
    rw [hv₁_eq, hαe₁]
    have hdiff :
        ((2 : ℝ) • volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 1 T +
          ((∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus
              (k + 3) T) -
            (∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus
              (k + 3) T))) -
          (2 : ℝ) • (Real.sqrt T • Bφ₀) =
        (2 : ℝ) • (volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 1 T -
          Real.sqrt T • Bφ₀) +
          ((∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus
              (k + 3) T) -
            (∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus
              (k + 3) T)) := by
      rw [smul_sub]; abel
    rw [hdiff]
    have htri1 :
        ‖(2 : ℝ) • (volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 1 T -
          Real.sqrt T • Bφ₀)‖ ≤ 2 * T := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left hV1_approx zero_le_two
    have htri2 :
        ‖(∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus
              (k + 3) T) -
            (∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus
              (k + 3) T)‖ ≤
          10 ^ 6 * T * Real.sqrt T + 10 ^ 6 * T * Real.sqrt T :=
      (norm_sub_le _ _).trans (add_le_add (htail_bnd uPlus huPlus_mem huPlus_eLp)
        (htail_bnd uMinus huMinus_mem huMinus_eLp))
    have htri := (norm_add_le _ _).trans (add_le_add htri1 htri2)
    have htail_small : 10 ^ 6 * T * Real.sqrt T ≤ T / 2 := by rw [hsqrtT]; norm_num
    calc
      ‖_‖ ≤ 2 * T + (10 ^ 6 * T * Real.sqrt T + 10 ^ 6 * T * Real.sqrt T) := htri
      _ ≤ 2 * T + (T / 2 + T / 2) := add_le_add le_rfl (add_le_add htail_small htail_small)
      _ = 3 * T := by ring
  have hη₂ : ‖v₂ - (α₂ : ℂ) • e₂‖ ≤ T / 10 := by
    have hαe₂ : (α₂ : ℂ) • e₂ = (2 : ℝ) • ((T / 2) • B2φ₀) := by
      have hne : ‖B2φ₀‖ ≠ 0 := hB2φ₀_pos.ne'
      have hneC : (‖B2φ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      calc
        (α₂ : ℂ) • e₂ = ((α₂ : ℂ) * (‖B2φ₀‖ : ℂ)⁻¹) • B2φ₀ := by
          dsimp only [e₂]; rw [smul_smul]
        _ = (T : ℂ) • B2φ₀ := by
          congr 1
          dsimp [α₂]
          push_cast
          field_simp [hneC]
        _ = T • B2φ₀ := hcoe_smul _ _
        _ = (2 * (T / 2)) • B2φ₀ := by rw [show (2 : ℝ) * (T / 2) = T by ring]
        _ = (2 : ℝ) • ((T / 2) • B2φ₀) := mul_smul _ _ _
    rw [hv₂_eq, hαe₂]
    have hdiff :
        ((2 : ℝ) • volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 2 T +
          ((∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus
              (k + 3) T) +
            (∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus
              (k + 3) T))) -
          (2 : ℝ) • ((T / 2) • B2φ₀) =
        (2 : ℝ) • (volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 2 T -
          (T / 2) • B2φ₀) +
          ((∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus
              (k + 3) T) +
            (∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus
              (k + 3) T)) := by
      rw [smul_sub]; abel
    rw [hdiff]
    have htri1 :
        ‖(2 : ℝ) • (volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus 2 T -
          (T / 2) • B2φ₀)‖ ≤ 2 * (T / 100) := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left hV2_approx zero_le_two
    have htri2 :
        ‖(∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uPlus
              (k + 3) T) +
            (∑' k, volterraTerm schrodingerGroup.toSemigroup errataN1CtrlR errataN1Phi0 uMinus
              (k + 3) T)‖ ≤
          10 ^ 6 * T * Real.sqrt T + 10 ^ 6 * T * Real.sqrt T :=
      (norm_add_le _ _).trans (add_le_add (htail_bnd uPlus huPlus_mem huPlus_eLp)
        (htail_bnd uMinus huMinus_mem huMinus_eLp))
    have htri := (norm_add_le _ _).trans (add_le_add htri1 htri2)
    have htail_small : 10 ^ 6 * T * Real.sqrt T ≤ T / 100 := by rw [hsqrtT]; norm_num
    calc
      ‖_‖ ≤ 2 * (T / 100) + (10 ^ 6 * T * Real.sqrt T + 10 ^ 6 * T * Real.sqrt T) := htri
      _ ≤ 2 * (T / 100) + (T / 100 + T / 100) :=
        add_le_add le_rfl (add_le_add htail_small htail_small)
      _ = (4 / 100 : ℝ) * T := by ring
      _ ≤ (1 / 10 : ℝ) * T := mul_le_mul_of_nonneg_right (by norm_num) hT_pos.le
      _ = T / 10 := by ring
  have hε₁ : 2 * (2 * T) ≤ (1 / 2 : ℝ) * α₁ - (3 * T) := by
    have hα₁_lb : 3 * Real.sqrt T ≤ α₁ := by
      dsimp [α₁]
      nlinarith only [norm_errataN1Ctrl_phi0_ge, Real.sqrt_nonneg T]
    have hsqrt_ge : 7 * T ≤ (1 / 2 : ℝ) * (3 * Real.sqrt T) - 3 * T := by
      rw [hsqrtT]
      norm_num [T]
    calc
      2 * (2 * T) = 4 * T := by ring
      _ ≤ 7 * T := mul_le_mul_of_nonneg_right (by norm_num) hT_pos.le
      _ ≤ (1 / 2 : ℝ) * (3 * Real.sqrt T) - 3 * T := hsqrt_ge
      _ ≤ (1 / 2 : ℝ) * α₁ - 3 * T :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hα₁_lb (by norm_num)) _
  have hε₂ : 4 * (2 * T) ≤ (1 / 2 : ℝ) * α₂ - (T / 10) := by
    have hα₂_lb : 60 * T ≤ α₂ := by
      dsimp [α₂]
      nlinarith only [norm_errataN1Ctrl2_phi0_ge, hT_pos]
    calc
      4 * (2 * T) = 8 * T := by ring
      _ ≤ (299 / 10 : ℝ) * T := mul_le_mul_of_nonneg_right (by norm_num) hT_pos.le
      _ = (1 / 2 : ℝ) * (60 * T) - T / 10 := by ring
      _ ≤ (1 / 2 : ℝ) * α₂ - T / 10 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hα₂_lb (by norm_num)) _
  have hwidth_C : 2 * T ≤ affineKolmogorovWidth ℂ RSet 1 := by
    rw [hRSet_eq]
    exact affineKolmogorovWidth_complex_three_ge he₁ he₂ horth rfl rfl (by positivity)
      (by positivity) hη₁ hη₂ hε₁ hε₂
  have hbdd_RSet : Bornology.IsBounded RSet := by
    rw [hRSet_eq]
    simp
  have hwidth_R : 2 * T ≤ affineKolmogorovWidth ℝ RSet 1 :=
    hwidth_C.trans (affineKolmogorovWidth_complex_le_real hbdd_RSet 1)
  refine ⟨hμ_lt, norm_errataN1Phi0, hφ0_dom, hK_ne, hKr, hdK, hsmall_L2, ?_, ?_⟩
  · exact hrhs_lt.trans_le hwidth_C
  · exact hrhs_lt.trans_le hwidth_R

end WidthGeometryAndMainTheorem

end Papers.arxiv_2403_06029

end

