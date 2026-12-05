module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08130.QuantizedDistance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sequences

/-!
# Quantized Production Models: Axioms and DEA Reductions

Formalization of the second half of Section 4.2 (axioms T1–T4, $\mathbb{Q}_\alpha$-convexity,
exponential technology correspondences, positive-$\alpha$ DEA Farrell reductions, and the
linear-programming characterization) of Walter Briec, Stéphane Mussard, and Paola Ravelojaona,
*Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production Technologies*
(`arXiv:2408.08130`, CC BY 4.0), in Lean under standard Lean axioms. Publicly re-exports
`QuantizedDistance` (§4.1 and §4.2a).

## Main declarations

- `isClosedTech_quantizedVRSTech`, `isClosedTech_quantizedCRSTech`: closedness (T1).
- `isQAlphaConvexProd_quantizedVRSTech`, `isQAlphaConvexProd_quantizedCRSTech`,
  `isQAlphaConvex_inputCorr_quantizedVRSTech`, `isQAlphaConvex_outputCorr_quantizedVRSTech`,
  `isQAlphaConvex_inputCorr_quantizedCRSTech`, `isQAlphaConvex_outputCorr_quantizedCRSTech`:
  $\mathbb{Q}_\alpha$-convexity of the quantized VRS/CRS graphs and fiber correspondences.
- `isGraphTransHomothetic_quantizedCRSTech`: graph translation homotheticity (T4) for CRS.
- `isBoundedTech_quantizedVRSTech`, `isBoundedTech_quantizedCRSTech`,
  `isProductionTech_quantizedVRSTech`, `isProductionTech_quantizedCRSTech`: boundedness (T2)
  and full `IsProductionTech` instances.
- `expTech_quantizedVRSTech_eq`, `expTech_quantizedCRSTech_eq`,
  `transInput_quantizedVRSTech_eq_min_farrellInput_ereal`,
  `transInput_quantizedVRSTech_eq_min_farrellInput`,
  `transInput_quantizedVRSTech_eq_farrellInput_ereal`,
  `transInput_quantizedVRSTech_eq_farrellInput`,
  `transOutput_quantizedVRSTech_eq_farrellOutput_ereal`,
  `transOutput_quantizedVRSTech_eq_farrellOutput`,
  `transOutput_quantizedCRSTech_eq_farrellOutput_ereal`,
  `transOutput_quantizedCRSTech_eq_farrellOutput`,
  `transInput_quantizedCRSTech_eq_min_farrellInput_ereal`,
  `transInput_quantizedCRSTech_eq_min_farrellInput`: positive-$\alpha$ exponential correspondences
  and DEA Farrell reductions (both for arbitrary $A \subset \mathbb{R}^{m+n}$ with the
  $\inf_i x_i$ orthant cap and for nonnegative-input datasets).
- `transInput_quantizedVRSTech_eq_min_lp`, `transInput_quantizedVRSTech_eq_lp`,
  `lp_inf_quantizedVRSTech_eq_exp`, `lp_inf_mem_quantizedVRSTech`: explicit §4.2
  linear-programming characterization of $\mathbb{D}_{\mathrm{in}}(x, y,
  T_{\mathbb{Q}_\alpha, V}(A))$ and attainment of the optimal multiplier
  $\inf \lambda = \mathbf{e}^{-\alpha \mathbb{D}_{\mathrm{in}}}$.

## Source correspondence

- §4.2 (axioms, DEA reductions, and LP characterization): `isClosedTech_quantizedVRSTech`,
  `isClosedTech_quantizedCRSTech`, `isQAlphaConvexProd_quantizedVRSTech`,
  `isQAlphaConvexProd_quantizedCRSTech`, `isGraphTransHomothetic_quantizedCRSTech`,
  `isBoundedTech_quantizedVRSTech`, `isBoundedTech_quantizedCRSTech`,
  `expTech_quantizedVRSTech_eq`, `expTech_quantizedCRSTech_eq`, the `transInput`/`transOutput`
  DEA reduction theorems, `transInput_quantizedVRSTech_eq_min_lp`,
  `transInput_quantizedVRSTech_eq_lp`, `lp_inf_quantizedVRSTech_eq_exp`, and
  `lp_inf_mem_quantizedVRSTech`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2408_08130

/-! ### Part 2b: Axioms, Exponential Correspondence, and DEA Reductions (§4.2) -/

section QuantizedModelsAndDEA

private lemma sigmaInvMap_coord_local {d : ℕ} {α : ℝ} (hα : α ≠ 0) {y : Fin d → ℝ}
    (hy : ∀ i, 0 < y i) (i : Fin d) : sigmaInvMap α y i = (1 / α) * Real.log (y i) := by
  have h := congr_fun (sigmaMap_sigmaInvMap hα hy) i
  rw [sigmaMap_apply] at h
  have hlog := congrArg Real.log h
  rw [Real.log_exp] at hlog
  rw [← hlog]; field_simp [hα]

private lemma one_div_mul_log_le_iff_of_pos {α S r : ℝ} (hα : 0 < α) (hS : 0 < S) :
    (1 / α) * Real.log S ≤ r ↔ S ≤ Real.exp (α * r) := by
  rw [one_div_mul_eq_div, div_le_iff₀ hα, mul_comm r α]
  exact ⟨fun h ↦ (Real.exp_log hS).symm.trans_le (Real.exp_le_exp.mpr h),
    fun h ↦ (Real.log_le_log hS h).trans_eq (Real.log_exp _)⟩

private lemma le_one_div_mul_log_iff_of_pos {α S r : ℝ} (hα : 0 < α) (hS : 0 < S) :
    r ≤ (1 / α) * Real.log S ↔ Real.exp (α * r) ≤ S := by
  rw [one_div_mul_eq_div, le_div_iff₀ hα, mul_comm r α]
  exact ⟨fun h ↦ (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hS),
    fun h ↦ (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h)⟩

private lemma one_div_mul_log_le_iff_of_neg {α S r : ℝ} (hα : α < 0) (hS : 0 < S) :
    (1 / α) * Real.log S ≤ r ↔ Real.exp (α * r) ≤ S := by
  rw [one_div_mul_eq_div, div_le_iff_of_neg hα, mul_comm r α]
  exact ⟨fun h ↦ (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hS),
    fun h ↦ (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h)⟩

private lemma le_one_div_mul_log_iff_of_neg {α S r : ℝ} (hα : α < 0) (hS : 0 < S) :
    r ≤ (1 / α) * Real.log S ↔ S ≤ Real.exp (α * r) := by
  rw [one_div_mul_eq_div, le_div_iff_of_neg hα, mul_comm r α]
  exact ⟨fun h ↦ (Real.exp_log hS).symm.trans_le (Real.exp_le_exp.mpr h),
    fun h ↦ (Real.log_le_log hS h).trans_eq (Real.log_exp _)⟩

private lemma ereal_neg_coe_mul_le {c : ℝ} (hc : 0 < c) {a b : EReal} (hab : a ≤ b) :
    -((c : ℝ) : EReal) * b ≤ -((c : ℝ) : EReal) * a := by
  cases a using EReal.rec with
  | bot =>
    cases b using EReal.rec with
    | bot => rfl
    | coe b => rw [← EReal.coe_neg, EReal.coe_mul_bot_of_neg (neg_lt_zero.mpr hc)]; exact le_top
    | top =>
      rw [← EReal.coe_neg, EReal.coe_mul_bot_of_neg (neg_lt_zero.mpr hc),
        EReal.coe_mul_top_of_neg (neg_lt_zero.mpr hc)]; exact bot_le
  | coe a =>
    cases b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe a))
    | coe b =>
      have hab' := EReal.coe_le_coe_iff.mp hab
      simp only [← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_le_coe_iff]; nlinarith
    | top => rw [← EReal.coe_neg, EReal.coe_mul_top_of_neg (neg_lt_zero.mpr hc)]; exact bot_le
  | top =>
    cases b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt bot_lt_top)
    | coe b => exact absurd hab (not_le_of_gt (EReal.coe_lt_top b))
    | top => rfl

private lemma exp_tendsto_of_pi_tendsto {d : ℕ} {α : ℝ} {u : ℕ → Fin d → ℝ} {p : Fin d → ℝ}
    (hu : Tendsto u atTop (𝓝 p)) (i : Fin d) :
    Tendsto (fun r ↦ Real.exp (α * u r i)) atTop (𝓝 (Real.exp (α * p i))) :=
  Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hu) i))

/-- For $\alpha \neq 0$, $T_{\mathbb{Q}_\alpha, V}(A)$ is closed (T1). -/
theorem isClosedTech_quantizedVRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsClosedTech (quantizedVRSTech α A) := by
  rw [isClosedTech_def, quantizedVRSTech_eq_sigmaConvexHull_add_cone]
  have hcomp : IsCompact (sigmaProdConvexHull α A) := by
    rw [sigmaProdConvexHull_eq_preimage_sigmaConvexHull]
    exact (prodJoinHomeo m n).isCompact_preimage.mpr (isCompact_sigmaConvexHull hα _)
  exact ((isClosed_freeDisposalCone m n).add_left_of_isCompact hcomp).inter
    ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n))

/-- For $\alpha \neq 0$, $T_{\mathbb{Q}_\alpha, C}(A)$ is closed (T1). -/
theorem isClosedTech_quantizedCRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsClosedTech (quantizedCRSTech α A) := by
  classical
  rw [isClosedTech_def]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have he : quantizedCRSTech α A = ∅ := by
      ext p; rw [mem_quantizedCRSTech_iff]; simp
    rw [he]; exact isClosed_empty
  let k₀ : Fin l := ⟨0, hl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have he : quantizedCRSTech α A = nonnegOrthant 0 ×ˢ nonnegOrthant n := by
      refine subset_antisymm (fun p hp ↦ by
        rw [mem_quantizedCRSTech_iff] at hp; exact ⟨hp.1, hp.2.1⟩) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
      rw [mem_quantizedCRSTech_iff]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨hx, hy, fun k ↦ if k = k₀ then 1 else 0,
          fun k ↦ by dsimp only; split_ifs <;> [exact zero_le_one; exact le_rfl],
          ⟨k₀, by simp⟩, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
      · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
        let t₀ : ℝ := ⨆ j : Fin n, y j - (A k₀).2 j
        refine ⟨hx, hy, fun k ↦ if k = k₀ then Real.exp (α * t₀) else 0,
          fun k ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; rfl],
          ⟨k₀, by simp [Real.exp_pos]⟩, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
        have hle : y j - (A k₀).2 j ≤ t₀ := le_ciSup (f := fun j : Fin n ↦ y j - (A k₀).2 j)
          (Set.finite_range _).bddAbove j
        have hsum : ∑ k, (if k = k₀ then Real.exp (α * t₀) else 0) * Real.exp (α * (A k).2 j) =
            Real.exp (α * (t₀ + (A k₀).2 j)) := by simp [← Real.exp_add, mul_add]
        rw [hsum, Real.log_exp]
        have : (1 / α) * (α * (t₀ + (A k₀).2 j)) = t₀ + (A k₀).2 j := by field_simp [hα]
        linarith
    rw [he]; exact (isClosed_nonnegOrthant 0).prod (isClosed_nonnegOrthant n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have he : quantizedCRSTech α A = nonnegOrthant m ×ˢ nonnegOrthant 0 := by
      refine subset_antisymm (fun p hp ↦ by
        rw [mem_quantizedCRSTech_iff] at hp; exact ⟨hp.1, hp.2.1⟩) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
      rw [mem_quantizedCRSTech_iff]
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      let t₀ : ℝ := ⨅ i : Fin m, x i - (A k₀).1 i
      refine ⟨hx, hy, fun k ↦ if k = k₀ then Real.exp (α * t₀) else 0,
        fun k ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; rfl],
        ⟨k₀, by simp [Real.exp_pos]⟩, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
      have hle : t₀ ≤ x i - (A k₀).1 i := ciInf_le (Set.finite_range _).bddBelow i
      have hsum : ∑ k, (if k = k₀ then Real.exp (α * t₀) else 0) * Real.exp (α * (A k).1 i) =
          Real.exp (α * (t₀ + (A k₀).1 i)) := by simp [← Real.exp_add, mul_add]
      rw [hsum, Real.log_exp]
      have : (1 / α) * (α * (t₀ + (A k₀).1 i)) = t₀ + (A k₀).1 i := by field_simp [hα]
      linarith
    rw [he]; exact (isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant 0)
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  simp only [mem_quantizedCRSTech_iff] at hu ⊢
  have hx_lim : Tendsto (fun r ↦ (u r).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hp
  have hy_lim : Tendsto (fun r ↦ (u r).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hp
  have hp1 : p.1 ∈ nonnegOrthant m :=
    (isClosed_nonnegOrthant m).mem_of_tendsto hx_lim (Eventually.of_forall fun r ↦ (hu r).1)
  have hp2 : p.2 ∈ nonnegOrthant n :=
    (isClosed_nonnegOrthant n).mem_of_tendsto hy_lim (Eventually.of_forall fun r ↦ (hu r).2.1)
  choose s hs0 hspos hle hge using fun r ↦ (hu r).2.2
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsubseq : ∀ {M : ℝ}, (∃ R : ℕ, ∀ r ≥ R, ∀ k, s r k ≤ M) →
      ∃ s₀ : Fin l → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 0 ≤ s₀ k) ∧
        Tendsto (fun r ↦ s (φ r)) atTop (𝓝 s₀) := by
    rintro M ⟨R, hR⟩
    obtain ⟨s₀, hs₀_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin l ↦ isCompact_Icc (a := (0 : ℝ)) (b := M)).tendsto_subseq
        (x := fun r ↦ s (r + R)) fun r k _ ↦ ⟨hs0 (r + R) k, hR (r + R) (Nat.le_add_left R r) k⟩
    exact ⟨s₀, fun r ↦ φ r + R, fun _ _ h ↦ Nat.add_lt_add_right (hφ_mono h) R,
      fun k ↦ (hs₀_mem k trivial).1, hφ_lim⟩
  have hsum_lim : ∀ {s₀ : Fin l → ℝ} {φ : ℕ → ℕ}, Tendsto (fun r ↦ s (φ r)) atTop (𝓝 s₀) →
      ∀ (v : Fin l → ℝ), Tendsto (fun r ↦ ∑ k, s (φ r) k * Real.exp (α * v k))
        atTop (𝓝 (∑ k, s₀ k * Real.exp (α * v k))) := fun hlim v ↦
    tendsto_finsetSum _ fun k _ ↦ ((tendsto_pi_nhds.mp hlim) k).mul tendsto_const_nhds
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · let j₀ : Fin n := ⟨0, hn⟩
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((exp_tendsto_of_pi_tendsto hy_lim j₀).eventually_le_const
      (lt_add_one (Real.exp (α * p.2 j₀))))
    obtain ⟨s₀, φ, hφ_mono, hs₀0, hφ_lim⟩ :=
      hsubseq (M := ⨆ k : Fin l, (Real.exp (α * p.2 j₀) + 1) / Real.exp (α * (A k).2 j₀))
        ⟨R, fun r hr k ↦ ((le_div_iff₀ (Real.exp_pos _)).mpr ((Finset.single_le_sum (fun k' _ ↦
          mul_nonneg (hs0 r k') (Real.exp_pos _).le) (Finset.mem_univ k)).trans
            (((le_one_div_mul_log_iff_of_neg hneg (sum_mul_exp_pos (hs0 r) (hspos r) _)).mp
              (hge r j₀)).trans (hR r hr)))).trans
                (le_ciSup (f := fun k : Fin l ↦
                  (Real.exp (α * p.2 j₀) + 1) / Real.exp (α * (A k).2 j₀))
                  (Set.finite_range _).bddAbove k)⟩
    have hle_lim : ∀ i, Real.exp (α * p.1 i) ≤ ∑ k, s₀ k * Real.exp (α * (A k).1 i) := fun i ↦
      le_of_tendsto_of_tendsto (exp_tendsto_of_pi_tendsto (hx_lim.comp hφ_mono.tendsto_atTop) i)
        (hsum_lim hφ_lim _) (Eventually.of_forall fun r ↦ (one_div_mul_log_le_iff_of_neg hneg
          (sum_mul_exp_pos (hs0 _) (hspos _) _)).mp (hle (φ r) i))
    have hge_lim : ∀ j, ∑ k, s₀ k * Real.exp (α * (A k).2 j) ≤ Real.exp (α * p.2 j) := fun j ↦
      le_of_tendsto_of_tendsto (hsum_lim hφ_lim _)
        (exp_tendsto_of_pi_tendsto (hy_lim.comp hφ_mono.tendsto_atTop) j)
        (Eventually.of_forall fun r ↦ (le_one_div_mul_log_iff_of_neg hneg
          (sum_mul_exp_pos (hs0 _) (hspos _) _)).mp (hge (φ r) j))
    have hs₀_pos : ∃ k, 0 < s₀ k := by
      by_contra hne; push Not at hne
      have hz : ∑ k, s₀ k * Real.exp (α * (A k).1 ⟨0, hm⟩) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [le_antisymm (hne k) (hs₀0 k), zero_mul]
      linarith [hle_lim ⟨0, hm⟩, Real.exp_pos (α * p.1 ⟨0, hm⟩)]
    exact ⟨hp1, hp2, s₀, hs₀0, hs₀_pos,
      fun i ↦ (one_div_mul_log_le_iff_of_neg hneg (sum_mul_exp_pos hs₀0 hs₀_pos _)).mpr (hle_lim i),
      fun j ↦ (le_one_div_mul_log_iff_of_neg hneg (sum_mul_exp_pos hs₀0 hs₀_pos _)).mpr (hge_lim j)⟩
  · let i₀ : Fin m := ⟨0, hm⟩
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((exp_tendsto_of_pi_tendsto hx_lim i₀).eventually_le_const
      (lt_add_one (Real.exp (α * p.1 i₀))))
    obtain ⟨s₀, φ, hφ_mono, hs₀0, hφ_lim⟩ :=
      hsubseq (M := ⨆ k : Fin l, (Real.exp (α * p.1 i₀) + 1) / Real.exp (α * (A k).1 i₀))
        ⟨R, fun r hr k ↦ ((le_div_iff₀ (Real.exp_pos _)).mpr ((Finset.single_le_sum (fun k' _ ↦
          mul_nonneg (hs0 r k') (Real.exp_pos _).le) (Finset.mem_univ k)).trans
            (((one_div_mul_log_le_iff_of_pos hpos (sum_mul_exp_pos (hs0 r) (hspos r) _)).mp
              (hle r i₀)).trans (hR r hr)))).trans
                (le_ciSup (f := fun k : Fin l ↦
                  (Real.exp (α * p.1 i₀) + 1) / Real.exp (α * (A k).1 i₀))
                  (Set.finite_range _).bddAbove k)⟩
    have hle_lim : ∀ i, ∑ k, s₀ k * Real.exp (α * (A k).1 i) ≤ Real.exp (α * p.1 i) := fun i ↦
      le_of_tendsto_of_tendsto (hsum_lim hφ_lim _)
        (exp_tendsto_of_pi_tendsto (hx_lim.comp hφ_mono.tendsto_atTop) i)
        (Eventually.of_forall fun r ↦ (one_div_mul_log_le_iff_of_pos hpos
          (sum_mul_exp_pos (hs0 _) (hspos _) _)).mp (hle (φ r) i))
    have hge_lim : ∀ j, Real.exp (α * p.2 j) ≤ ∑ k, s₀ k * Real.exp (α * (A k).2 j) := fun j ↦
      le_of_tendsto_of_tendsto (exp_tendsto_of_pi_tendsto (hy_lim.comp hφ_mono.tendsto_atTop) j)
        (hsum_lim hφ_lim _) (Eventually.of_forall fun r ↦ (le_one_div_mul_log_iff_of_pos hpos
          (sum_mul_exp_pos (hs0 _) (hspos _) _)).mp (hge (φ r) j))
    have hs₀_pos : ∃ k, 0 < s₀ k := by
      by_contra hne; push Not at hne
      have hz : ∑ k, s₀ k * Real.exp (α * (A k).2 ⟨0, hn⟩) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [le_antisymm (hne k) (hs₀0 k), zero_mul]
      linarith [hge_lim ⟨0, hn⟩, Real.exp_pos (α * p.2 ⟨0, hn⟩)]
    exact ⟨hp1, hp2, s₀, hs₀0, hs₀_pos,
      fun i ↦ (one_div_mul_log_le_iff_of_pos hpos (sum_mul_exp_pos hs₀0 hs₀_pos _)).mpr (hle_lim i),
      fun j ↦ (le_one_div_mul_log_iff_of_pos hpos (sum_mul_exp_pos hs₀0 hs₀_pos _)).mpr (hge_lim j)⟩

private lemma sigmaInvMap_nonneg_of_convex_combo {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {x₁ x₂ : Fin d → ℝ} (hx₁ : x₁ ∈ nonnegOrthant d) (hx₂ : x₂ ∈ nonnegOrthant d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sigmaInvMap α (a • sigmaMap α x₁ + b • sigmaMap α x₂) ∈ nonnegOrthant d := fun i ↦ by
  have hall_pos : ∀ j, 0 < (a • sigmaMap α x₁ + b • sigmaMap α x₂) j := fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sigmaMap_apply]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp [Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (Real.exp_pos _))
        (mul_nonneg hb (Real.exp_pos _).le)
  rw [sigmaInvMap_coord_local hα hall_pos i]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sigmaMap_apply]
  have hpos_sum : 0 < a * Real.exp (α * x₁ i) + b * Real.exp (α * x₂ i) := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp [Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (Real.exp_pos _))
        (mul_nonneg hb (Real.exp_pos _).le)
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have h1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (hx₁ i))
    have h2 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (hx₂ i))
    exact mul_nonneg_of_nonpos_of_nonpos (one_div_nonpos.mpr hneg.le)
      (Real.log_nonpos hpos_sum.le (by nlinarith))
  · have h1 := Real.one_le_exp (mul_nonneg hpos.le (hx₁ i))
    have h2 := Real.one_le_exp (mul_nonneg hpos.le (hx₂ i))
    exact mul_nonneg (one_div_nonneg.mpr hpos.le) (Real.log_nonneg (by nlinarith))

private lemma combo_pos {a b u₁ u₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) : 0 < a * u₁ + b * u₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hu₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu₁) (mul_nonneg hb hu₂.le)

private lemma log_sum_le_combo {l : ℕ} {α : ℝ} (hα : α ≠ 0) {s₁ s₂ : Fin l → ℝ}
    (hs₁0 : ∀ k, 0 ≤ s₁ k) (hs₁p : ∃ k, 0 < s₁ k) (hs₂0 : ∀ k, 0 ≤ s₂ k) (hs₂p : ∃ k, 0 < s₂ k)
    {v : Fin l → ℝ} {r₁ r₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hr₁ : (1 / α) * Real.log (∑ k, s₁ k * Real.exp (α * v k)) ≤ r₁)
    (hr₂ : (1 / α) * Real.log (∑ k, s₂ k * Real.exp (α * v k)) ≤ r₂) :
    (1 / α) * Real.log (∑ k, (a * s₁ k + b * s₂ k) * Real.exp (α * v k)) ≤
      (1 / α) * Real.log (a * Real.exp (α * r₁) + b * Real.exp (α * r₂)) := by
  have hspos : ∃ k, 0 < a * s₁ k + b * s₂ k := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; obtain ⟨k, hk⟩ := hs₂p; exact ⟨k, by simpa⟩
    · obtain ⟨k, hk⟩ := hs₁p
      exact ⟨k, add_pos_of_pos_of_nonneg (mul_pos ha' hk) (mul_nonneg hb (hs₂0 k))⟩
  have hS1 := sum_mul_exp_pos hs₁0 hs₁p (fun k ↦ α * v k)
  have hS2 := sum_mul_exp_pos hs₂0 hs₂p (fun k ↦ α * v k)
  have hS := sum_mul_exp_pos (fun k ↦ add_nonneg (mul_nonneg ha (hs₁0 k)) (mul_nonneg hb (hs₂0 k)))
    hspos (fun k ↦ α * v k)
  have hlin : ∑ k, (a * s₁ k + b * s₂ k) * Real.exp (α * v k) =
      a * (∑ k, s₁ k * Real.exp (α * v k)) + b * (∑ k, s₂ k * Real.exp (α * v k)) := by
    simp [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have harg_pos := combo_pos ha hb hab (Real.exp_pos (α * r₁)) (Real.exp_pos (α * r₂))
  have hcancel : ∀ z : ℝ, α * ((1 / α) * z) = z := fun z ↦ by
    rw [← mul_assoc, mul_one_div_cancel hα, one_mul]
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · rw [one_div_mul_log_le_iff_of_neg hneg hS, hcancel, Real.exp_log harg_pos, hlin]
    have := (one_div_mul_log_le_iff_of_neg hneg hS1).mp hr₁
    have := (one_div_mul_log_le_iff_of_neg hneg hS2).mp hr₂; nlinarith
  · rw [one_div_mul_log_le_iff_of_pos hpos hS, hcancel, Real.exp_log harg_pos, hlin]
    have := (one_div_mul_log_le_iff_of_pos hpos hS1).mp hr₁
    have := (one_div_mul_log_le_iff_of_pos hpos hS2).mp hr₂; nlinarith

private lemma combo_le_log_sum {l : ℕ} {α : ℝ} (hα : α ≠ 0) {s₁ s₂ : Fin l → ℝ}
    (hs₁0 : ∀ k, 0 ≤ s₁ k) (hs₁p : ∃ k, 0 < s₁ k) (hs₂0 : ∀ k, 0 ≤ s₂ k) (hs₂p : ∃ k, 0 < s₂ k)
    {v : Fin l → ℝ} {r₁ r₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hr₁ : r₁ ≤ (1 / α) * Real.log (∑ k, s₁ k * Real.exp (α * v k)))
    (hr₂ : r₂ ≤ (1 / α) * Real.log (∑ k, s₂ k * Real.exp (α * v k))) :
    (1 / α) * Real.log (a * Real.exp (α * r₁) + b * Real.exp (α * r₂)) ≤
      (1 / α) * Real.log (∑ k, (a * s₁ k + b * s₂ k) * Real.exp (α * v k)) := by
  have hspos : ∃ k, 0 < a * s₁ k + b * s₂ k := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; obtain ⟨k, hk⟩ := hs₂p; exact ⟨k, by simpa⟩
    · obtain ⟨k, hk⟩ := hs₁p
      exact ⟨k, add_pos_of_pos_of_nonneg (mul_pos ha' hk) (mul_nonneg hb (hs₂0 k))⟩
  have hS1 := sum_mul_exp_pos hs₁0 hs₁p (fun k ↦ α * v k)
  have hS2 := sum_mul_exp_pos hs₂0 hs₂p (fun k ↦ α * v k)
  have hS := sum_mul_exp_pos (fun k ↦ add_nonneg (mul_nonneg ha (hs₁0 k)) (mul_nonneg hb (hs₂0 k)))
    hspos (fun k ↦ α * v k)
  have hlin : ∑ k, (a * s₁ k + b * s₂ k) * Real.exp (α * v k) =
      a * (∑ k, s₁ k * Real.exp (α * v k)) + b * (∑ k, s₂ k * Real.exp (α * v k)) := by
    simp [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have harg_pos := combo_pos ha hb hab (Real.exp_pos (α * r₁)) (Real.exp_pos (α * r₂))
  have hcancel : ∀ z : ℝ, α * ((1 / α) * z) = z := fun z ↦ by
    rw [← mul_assoc, mul_one_div_cancel hα, one_mul]
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · rw [le_one_div_mul_log_iff_of_neg hneg hS, hcancel, Real.exp_log harg_pos, hlin]
    have := (le_one_div_mul_log_iff_of_neg hneg hS1).mp hr₁
    have := (le_one_div_mul_log_iff_of_neg hneg hS2).mp hr₂; nlinarith
  · rw [le_one_div_mul_log_iff_of_pos hpos hS, hcancel, Real.exp_log harg_pos, hlin]
    have := (le_one_div_mul_log_iff_of_pos hpos hS1).mp hr₁
    have := (le_one_div_mul_log_iff_of_pos hpos hS2).mp hr₂; nlinarith

/-- For $\alpha \neq 0$, $T_{\mathbb{Q}_\alpha, V}(A)$ is $\mathbb{Q}_\alpha$-convex. -/
theorem isQAlphaConvexProd_quantizedVRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsQAlphaConvexProd α (quantizedVRSTech α A) := by
  rintro _ ⟨⟨x₁, y₁⟩, h₁, rfl⟩ _ ⟨⟨x₂, y₂⟩, h₂, rfl⟩ a b ha hb hab
  rw [mem_quantizedVRSTech_iff] at h₁ h₂
  rcases h₁ with ⟨hx₁, hy₁, s₁, hs₁0, hs₁1, hle₁, hge₁⟩
  rcases h₂ with ⟨hx₂, hy₂, s₂, hs₂0, hs₂1, hle₂, hge₂⟩
  let u := a • sigmaMap α x₁ + b • sigmaMap α x₂
  let v := a • sigmaMap α y₁ + b • sigmaMap α y₂
  have hu_pos : ∀ i, 0 < u i := fun i ↦ by
    simpa [u, sigmaMap_apply] using combo_pos ha hb hab (Real.exp_pos _) (Real.exp_pos _)
  have hv_pos : ∀ j, 0 < v j := fun j ↦ by
    simpa [v, sigmaMap_apply] using combo_pos ha hb hab (Real.exp_pos _) (Real.exp_pos _)
  refine ⟨(sigmaInvMap α u, sigmaInvMap α v), ?_, ?_⟩
  · rw [mem_quantizedVRSTech_iff]
    refine ⟨sigmaInvMap_nonneg_of_convex_combo hα hx₁ hx₂ ha hb hab,
      sigmaInvMap_nonneg_of_convex_combo hα hy₁ hy₂ ha hb hab, fun k ↦ a * s₁ k + b * s₂ k,
      fun k ↦ add_nonneg (mul_nonneg ha (hs₁0 k)) (mul_nonneg hb (hs₂0 k)),
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁1, hs₂1, hab],
      fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only; rw [sigmaInvMap_coord_local hα hu_pos i]
      simpa [u, sigmaMap_apply] using log_sum_le_combo hα hs₁0
        (exists_pos_of_sum_eq_one hs₁0 hs₁1) hs₂0 (exists_pos_of_sum_eq_one hs₂0 hs₂1)
        ha hb hab (hle₁ i) (hle₂ i)
    · dsimp only; rw [sigmaInvMap_coord_local hα hv_pos j]
      simpa [v, sigmaMap_apply] using combo_le_log_sum hα hs₁0
        (exists_pos_of_sum_eq_one hs₁0 hs₁1) hs₂0 (exists_pos_of_sum_eq_one hs₂0 hs₂1)
        ha hb hab (hge₁ j) (hge₂ j)
  · exact Prod.ext ((sigmaMap_sigmaInvMap hα hu_pos).trans rfl)
      ((sigmaMap_sigmaInvMap hα hv_pos).trans rfl)

/-- For $\alpha \neq 0$, $T_{\mathbb{Q}_\alpha, C}(A)$ is $\mathbb{Q}_\alpha$-convex. -/
theorem isQAlphaConvexProd_quantizedCRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsQAlphaConvexProd α (quantizedCRSTech α A) := by
  rintro _ ⟨⟨x₁, y₁⟩, h₁, rfl⟩ _ ⟨⟨x₂, y₂⟩, h₂, rfl⟩ a b ha hb hab
  rw [mem_quantizedCRSTech_iff] at h₁ h₂
  rcases h₁ with ⟨hx₁, hy₁, s₁, hs₁0, hs₁p, hle₁, hge₁⟩
  rcases h₂ with ⟨hx₂, hy₂, s₂, hs₂0, hs₂p, hle₂, hge₂⟩
  let u := a • sigmaMap α x₁ + b • sigmaMap α x₂
  let v := a • sigmaMap α y₁ + b • sigmaMap α y₂
  have hu_pos : ∀ i, 0 < u i := fun i ↦ by
    simpa [u, sigmaMap_apply] using combo_pos ha hb hab (Real.exp_pos _) (Real.exp_pos _)
  have hv_pos : ∀ j, 0 < v j := fun j ↦ by
    simpa [v, sigmaMap_apply] using combo_pos ha hb hab (Real.exp_pos _) (Real.exp_pos _)
  have hspos : ∃ k, 0 < a * s₁ k + b * s₂ k := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; obtain ⟨k, hk⟩ := hs₂p; exact ⟨k, by simpa⟩
    · obtain ⟨k, hk⟩ := hs₁p
      exact ⟨k, add_pos_of_pos_of_nonneg (mul_pos ha' hk) (mul_nonneg hb (hs₂0 k))⟩
  refine ⟨(sigmaInvMap α u, sigmaInvMap α v), ?_, ?_⟩
  · rw [mem_quantizedCRSTech_iff]
    refine ⟨sigmaInvMap_nonneg_of_convex_combo hα hx₁ hx₂ ha hb hab,
      sigmaInvMap_nonneg_of_convex_combo hα hy₁ hy₂ ha hb hab, fun k ↦ a * s₁ k + b * s₂ k,
      fun k ↦ add_nonneg (mul_nonneg ha (hs₁0 k)) (mul_nonneg hb (hs₂0 k)), hspos,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only; rw [sigmaInvMap_coord_local hα hu_pos i]
      simpa [u, sigmaMap_apply] using
        log_sum_le_combo hα hs₁0 hs₁p hs₂0 hs₂p ha hb hab (hle₁ i) (hle₂ i)
    · dsimp only; rw [sigmaInvMap_coord_local hα hv_pos j]
      simpa [v, sigmaMap_apply] using
        combo_le_log_sum hα hs₁0 hs₁p hs₂0 hs₂p ha hb hab (hge₁ j) (hge₂ j)
  · exact Prod.ext ((sigmaMap_sigmaInvMap hα hu_pos).trans rfl)
      ((sigmaMap_sigmaInvMap hα hv_pos).trans rfl)

/-- Input correspondence $L(y)$ of $T_{\mathbb{Q}_\alpha, V}(A)$ is $\mathbb{Q}_\alpha$-convex. -/
theorem isQAlphaConvex_inputCorr_quantizedVRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (y : Fin n → ℝ) :
    IsQAlphaConvex α (inputCorr (quantizedVRSTech α A) y) :=
  (isQAlphaConvexProd_quantizedVRSTech hα A).inputCorr y

/-- Output correspondence $P(x)$ of $T_{\mathbb{Q}_\alpha, V}(A)$ is $\mathbb{Q}_\alpha$-convex. -/
theorem isQAlphaConvex_outputCorr_quantizedVRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) :
    IsQAlphaConvex α (outputCorr (quantizedVRSTech α A) x) :=
  (isQAlphaConvexProd_quantizedVRSTech hα A).outputCorr x

/-- Input correspondence $L(y)$ of $T_{\mathbb{Q}_\alpha, C}(A)$ is $\mathbb{Q}_\alpha$-convex. -/
theorem isQAlphaConvex_inputCorr_quantizedCRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (y : Fin n → ℝ) :
    IsQAlphaConvex α (inputCorr (quantizedCRSTech α A) y) :=
  (isQAlphaConvexProd_quantizedCRSTech hα A).inputCorr y

/-- Output correspondence $P(x)$ of $T_{\mathbb{Q}_\alpha, C}(A)$ is $\mathbb{Q}_\alpha$-convex. -/
theorem isQAlphaConvex_outputCorr_quantizedCRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) :
    IsQAlphaConvex α (outputCorr (quantizedCRSTech α A) x) :=
  (isQAlphaConvexProd_quantizedCRSTech hα A).outputCorr x

/-- For $\alpha \neq 0$, $T_{\mathbb{Q}_\alpha, C}(A)$ is graph-translation homothetic (T4). -/
theorem isGraphTransHomothetic_quantizedCRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsGraphTransHomothetic (quantizedCRSTech α A) := by
  rintro delta x y hxy hx' hy'
  rw [mem_quantizedCRSTech_iff] at hxy ⊢
  rcases hxy with ⟨_, _, s, hs0, ⟨k₀, hk₀⟩, hle, hge⟩
  refine ⟨hx', hy', fun k ↦ Real.exp (α * delta) * s k,
    fun k ↦ mul_nonneg (Real.exp_pos _).le (hs0 k),
    ⟨k₀, mul_pos (Real.exp_pos _) hk₀⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hsum : ∑ k, (Real.exp (α * delta) * s k) * Real.exp (α * (A k).1 i) =
        Real.exp (α * delta) * ∑ k, s k * Real.exp (α * (A k).1 i) := by
      simp [mul_assoc, Finset.mul_sum]
    have hS := sum_mul_exp_pos hs0 ⟨k₀, hk₀⟩ (fun k ↦ α * (A k).1 i)
    rw [hsum, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp, mul_add]
    have heq : (1 / α) * (α * delta) = delta := by field_simp [hα]
    linarith [hle i]
  · have hsum : ∑ k, (Real.exp (α * delta) * s k) * Real.exp (α * (A k).2 j) =
        Real.exp (α * delta) * ∑ k, s k * Real.exp (α * (A k).2 j) := by
      simp [mul_assoc, Finset.mul_sum]
    have hS := sum_mul_exp_pos hs0 ⟨k₀, hk₀⟩ (fun k ↦ α * (A k).2 j)
    rw [hsum, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp, mul_add]
    have heq : (1 / α) * (α * delta) = delta := by field_simp [hα]
    linarith [hge j]

private lemma dist_pi_zero_le_nonneg {d : ℕ} {v : Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, v i ≤ C) : dist v 0 ≤ C :=
  (dist_pi_le_iff hC).2 fun i ↦ by
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hv i)]; exact hle i

/-- For $\alpha \neq 0$, $T_{\mathbb{Q}_\alpha, V}(A)$ satisfies boundedness (T2). -/
theorem isBoundedTech_quantizedVRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsBoundedTech (quantizedVRSTech α A) := by
  rintro z _
  let B : ℝ := ∑ k : Fin l, ∑ j : Fin n, |(A k).2 j|
  let R : ℝ := max (dist z.1 0) B
  have hR_nn : 0 ≤ R := le_trans dist_nonneg (le_max_left _ _)
  refine (Metric.isBounded_closedBall (x := (0 : (Fin m → ℝ) × (Fin n → ℝ)))
    (r := R)).subset fun w ⟨hw, hzw⟩ ↦ ?_
  rw [mem_quantizedVRSTech_iff] at hw
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  refine ⟨dist_pi_zero_le_nonneg hR_nn hw.1 fun i ↦ ?_,
    dist_pi_zero_le_nonneg hR_nn hw.2.1 fun j ↦ ?_⟩
  · have hdz : |z.1 i| ≤ dist z.1 0 := by simpa [Real.dist_eq] using dist_le_pi_dist z.1 0 i
    exact (sub_nonneg.mp (hzw.1 i)).trans ((le_abs_self _).trans (hdz.trans (le_max_left _ _)))
  · obtain ⟨_, _, s, hs0, hs1, _, hge⟩ := hw
    have hB : ∀ k, (A k).2 j ≤ B := fun k ↦ by
      have h1 : (A k).2 j ≤ ∑ j' : Fin n, |(A k).2 j'| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun j' : Fin n ↦ |(A k).2 j'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
      have h2 : (∑ j' : Fin n, |(A k).2 j'|) ≤ B := Finset.single_le_sum
        (f := fun k' : Fin l ↦ ∑ j' : Fin n, |(A k').2 j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      exact h1.trans h2
    have hS := sum_mul_exp_pos hs0 (exists_pos_of_sum_eq_one hs0 hs1) (fun k ↦ α * (A k).2 j)
    refine (hge j).trans ((le_max_right _ _).trans' ?_)
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · rw [one_div_mul_log_le_iff_of_neg hneg hS]
      calc Real.exp (α * B) = ∑ k, s k * Real.exp (α * B) := by rw [← Finset.sum_mul, hs1, one_mul]
        _ ≤ ∑ k, s k * Real.exp (α * (A k).2 j) := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left (hB k) hneg.le)) (hs0 k)
    · rw [one_div_mul_log_le_iff_of_pos hpos hS]
      calc ∑ k, s k * Real.exp (α * (A k).2 j) ≤ ∑ k, s k * Real.exp (α * B) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hB k) hpos.le)) (hs0 k)
        _ = Real.exp (α * B) := by rw [← Finset.sum_mul, hs1, one_mul]

/-- For $\alpha \neq 0$ and $1 \le m$, $T_{\mathbb{Q}_\alpha, C}(A)$ satisfies boundedness (T2). -/
theorem isBoundedTech_quantizedCRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0) (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsBoundedTech (quantizedCRSTech α A) := by
  rintro z _
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hempty : {w ∈ quantizedCRSTech α A | z - w ∈ freeDisposalCone m n} = ∅ := by
      ext w; simp [mem_quantizedCRSTech_iff]
    rw [hempty]; exact Bornology.isBounded_empty
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  let i₀ : Fin m := ⟨0, hm⟩
  let c : Fin n → ℝ := fun j ↦
    if 0 < α then ⨆ k : Fin l, Real.exp (α * (A k).2 j) / Real.exp (α * (A k).1 i₀)
    else ⨅ k : Fin l, Real.exp (α * (A k).2 j) / Real.exp (α * (A k).1 i₀)
  have hc_pos : ∀ j, 0 < c j := fun j ↦ by
    dsimp only [c]; split_ifs
    · refine lt_of_lt_of_le (div_pos (Real.exp_pos _) (Real.exp_pos _))
        (le_ciSup (f := fun k : Fin l ↦ Real.exp (α * (A k).2 j) / Real.exp (α * (A k).1 i₀))
          (Set.finite_range _).bddAbove (⟨0, hl⟩ : Fin l))
    · obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite
        (f := fun k : Fin l ↦ Real.exp (α * (A k).2 j) / Real.exp (α * (A k).1 i₀))
      rw [← hk₁]; exact div_pos (Real.exp_pos _) (Real.exp_pos _)
  let bound : Fin n → ℝ := fun j ↦ max 0 ((1 / α) * Real.log (c j * Real.exp (α * z.1 i₀)))
  let B : ℝ := if hn : 0 < n then have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    ⨆ j : Fin n, bound j else 0
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; split_ifs with hn
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      exact le_ciSup_of_le (Set.finite_range bound).bddAbove ⟨0, hn⟩ (le_max_left _ _)
    · exact le_rfl
  let R : ℝ := max (dist z.1 0) B
  have hR_nn : 0 ≤ R := le_trans dist_nonneg (le_max_left _ _)
  refine (Metric.isBounded_closedBall (x := (0 : (Fin m → ℝ) × (Fin n → ℝ)))
    (r := R)).subset fun w ⟨hw, hzw⟩ ↦ ?_
  rw [mem_quantizedCRSTech_iff] at hw
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  refine ⟨dist_pi_zero_le_nonneg hR_nn hw.1 fun i ↦ ?_,
    dist_pi_zero_le_nonneg hR_nn hw.2.1 fun j ↦ ?_⟩
  · have hdz : |z.1 i| ≤ dist z.1 0 := by simpa [Real.dist_eq] using dist_le_pi_dist z.1 0 i
    exact (sub_nonneg.mp (hzw.1 i)).trans ((le_abs_self _).trans (hdz.trans (le_max_left _ _)))
  · obtain ⟨_, _, s, hs0, hspos, hle, hge⟩ := hw
    have hwz : w.1 i₀ ≤ z.1 i₀ := sub_nonneg.mp (hzw.1 i₀)
    have hS1 := sum_mul_exp_pos hs0 hspos (fun k ↦ α * (A k).1 i₀)
    have hS2 := sum_mul_exp_pos hs0 hspos (fun k ↦ α * (A k).2 j)
    have hle_j : w.2 j ≤ (1 / α) * Real.log (c j * Real.exp (α * z.1 i₀)) := by
      rcases lt_or_gt_of_ne hα with hneg | hpos
      · rw [le_one_div_mul_log_iff_of_neg hneg (mul_pos (hc_pos j) (Real.exp_pos _))]
        have hc_le : ∀ k, c j * Real.exp (α * (A k).1 i₀) ≤ Real.exp (α * (A k).2 j) := by
          intro k; refine (le_div_iff₀ (Real.exp_pos _)).mp ?_
          dsimp only [c]; split_ifs with hp; · linarith
          · exact ciInf_le (Set.finite_range _).bddBelow k
        calc c j * Real.exp (α * z.1 i₀)
            ≤ c j * Real.exp (α * w.1 i₀) := mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hwz hneg.le)) (hc_pos j).le
          _ ≤ c j * ∑ k, s k * Real.exp (α * (A k).1 i₀) := mul_le_mul_of_nonneg_left
              ((one_div_mul_log_le_iff_of_neg hneg hS1).mp (hle i₀)) (hc_pos j).le
          _ = ∑ k, s k * (c j * Real.exp (α * (A k).1 i₀)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ ∑ k, s k * Real.exp (α * (A k).2 j) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hc_le k) (hs0 k)
          _ ≤ Real.exp (α * w.2 j) := (le_one_div_mul_log_iff_of_neg hneg hS2).mp (hge j)
      · rw [le_one_div_mul_log_iff_of_pos hpos (mul_pos (hc_pos j) (Real.exp_pos _))]
        have hle_c : ∀ k, Real.exp (α * (A k).2 j) ≤ c j * Real.exp (α * (A k).1 i₀) := by
          intro k; refine (div_le_iff₀ (Real.exp_pos _)).mp ?_
          dsimp only [c]; split_ifs with hp
          · exact le_ciSup
              (f := fun k : Fin l ↦ Real.exp (α * (A k).2 j) / Real.exp (α * (A k).1 i₀))
              (Set.finite_range _).bddAbove k
          · exact absurd hpos hp
        calc Real.exp (α * w.2 j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j) :=
              (le_one_div_mul_log_iff_of_pos hpos hS2).mp (hge j)
          _ ≤ ∑ k, s k * (c j * Real.exp (α * (A k).1 i₀)) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle_c k) (hs0 k)
          _ = c j * ∑ k, s k * Real.exp (α * (A k).1 i₀) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ c j * Real.exp (α * w.1 i₀) := mul_le_mul_of_nonneg_left
              ((one_div_mul_log_le_iff_of_pos hpos hS1).mp (hle i₀)) (hc_pos j).le
          _ ≤ c j * Real.exp (α * z.1 i₀) := mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwz hpos.le)) (hc_pos j).le
    have hbound_le_B : bound j ≤ B := by
      dsimp only [B]; split_ifs with hn'; · exact le_ciSup (Set.finite_range bound).bddAbove j
      · exact absurd j.pos hn'
    exact hle_j.trans ((le_max_right 0 _).trans (hbound_le_B.trans (le_max_right _ _)))

/-- For $\alpha \neq 0$, $T_{\mathbb{Q}_\alpha, V}(A)$ is a valid production technology
(`IsProductionTech`). -/
theorem isProductionTech_quantizedVRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsProductionTech (quantizedVRSTech α A) where
  subset_nonnegOrthant p hp := by rw [mem_quantizedVRSTech_iff] at hp; exact ⟨hp.1, hp.2.1⟩
  isClosed := isClosedTech_quantizedVRSTech hα A
  isBounded := isBoundedTech_quantizedVRSTech hα A
  isStronglyDisposable := isStronglyDisposable_quantizedVRSTech α A

/-- For $\alpha \neq 0$ and $1 \le m$, $T_{\mathbb{Q}_\alpha, C}(A)$ is a valid production
technology (`IsProductionTech`). -/
theorem isProductionTech_quantizedCRSTech {l m n : ℕ} {α : ℝ} (hα : α ≠ 0) (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsProductionTech (quantizedCRSTech α A) where
  subset_nonnegOrthant p hp := by rw [mem_quantizedCRSTech_iff] at hp; exact ⟨hp.1, hp.2.1⟩
  isClosed := isClosedTech_quantizedCRSTech hα A
  isBounded := isBoundedTech_quantizedCRSTech hα hm A
  isStronglyDisposable := isStronglyDisposable_quantizedCRSTech α A

/-- For $\alpha > 0$, $\mathbf{e}^{\alpha T_{\mathbb{Q}_\alpha, V}(A)}$ equals
$T_V(\mathbf{e}^{\alpha A}) \cap ([1, \infty)^m \times [1, \infty)^n)$. -/
theorem expTech_quantizedVRSTech_eq {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    expTech α (quantizedVRSTech α A) =
      deaVRSTech (sigmaProdMap α ∘ A) ∩
        ((Set.univ.pi fun _ : Fin m ↦ Set.Ici (1 : ℝ)) ×ˢ
          (Set.univ.pi fun _ : Fin n ↦ Set.Ici (1 : ℝ))) := by
  ext ⟨u, v⟩; rw [mem_expTech_iff]; constructor
  · rintro ⟨⟨x, y⟩, hxy, heq⟩
    rw [mem_quantizedVRSTech_iff] at hxy
    rcases hxy with ⟨hx, hy, s, hs0, hs1, hle, hge⟩
    have hux : sigmaMap α x = u := by simpa [sigmaProdMap_fst] using congrArg Prod.fst heq
    have hvy : sigmaMap α y = v := by simpa [sigmaProdMap_snd] using congrArg Prod.snd heq
    subst hux; subst hvy
    have hu1 : ∀ i, 1 ≤ sigmaMap α x i := fun i ↦ Real.one_le_exp (mul_nonneg hα.le (hx i))
    have hv1 : ∀ j, 1 ≤ sigmaMap α y j := fun j ↦ Real.one_le_exp (mul_nonneg hα.le (hy j))
    refine ⟨⟨fun i ↦ (zero_le_one.trans (hu1 i)), fun j ↦ (zero_le_one.trans (hv1 j)),
      s, hs0, hs1, fun i ↦ ?_, fun j ↦ ?_⟩, ⟨fun i _ ↦ hu1 i, fun j _ ↦ hv1 j⟩⟩
    · exact (one_div_mul_log_le_iff_of_pos hα
        (sum_mul_exp_pos hs0 (exists_pos_of_sum_eq_one hs0 hs1) _)).mp (hle i)
    · exact (le_one_div_mul_log_iff_of_pos hα
        (sum_mul_exp_pos hs0 (exists_pos_of_sum_eq_one hs0 hs1) _)).mp (hge j)
  · rintro ⟨⟨_, _, s, hs0, hs1, hle, hge⟩, ⟨hu1, hv1⟩⟩
    have hu_pos : ∀ i, 0 < u i := fun i ↦ zero_lt_one.trans_le (hu1 i trivial)
    have hv_pos : ∀ j, 0 < v j := fun j ↦ zero_lt_one.trans_le (hv1 j trivial)
    refine ⟨sigmaProdInvMap α (u, v), ?_, sigmaProdMap_sigmaProdInvMap hα.ne' hu_pos hv_pos⟩
    rw [mem_quantizedVRSTech_iff]
    refine ⟨fun i ↦ mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg (hu1 i trivial)),
      fun j ↦ mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg (hv1 j trivial)),
      s, hs0, hs1, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hS := sum_mul_exp_pos hs0 (exists_pos_of_sum_eq_one hs0 hs1) (fun k ↦ α * (A k).1 i)
      rw [one_div_mul_log_le_iff_of_pos hα hS, sigmaProdInvMap_fst,
        sigmaInvMap_coord_local hα.ne' hu_pos i, ← mul_assoc, mul_one_div_cancel hα.ne', one_mul,
        Real.exp_log (hu_pos i)]
      exact hle i
    · have hS := sum_mul_exp_pos hs0 (exists_pos_of_sum_eq_one hs0 hs1) (fun k ↦ α * (A k).2 j)
      rw [le_one_div_mul_log_iff_of_pos hα hS, sigmaProdInvMap_snd,
        sigmaInvMap_coord_local hα.ne' hv_pos j, ← mul_assoc, mul_one_div_cancel hα.ne', one_mul,
        Real.exp_log (hv_pos j)]
      exact hge j

/-- For $\alpha > 0$ (assuming $l > 0$ or $n \ge 1$),
$\mathbf{e}^{\alpha T_{\mathbb{Q}_\alpha, C}(A)}$ equals
$T_C(\mathbf{e}^{\alpha A}) \cap ([1, \infty)^m \times [1, \infty)^n)$. -/
theorem expTech_quantizedCRSTech_eq {l m n : ℕ} {α : ℝ} (hα : 0 < α) (hln : 0 < l ∨ 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    expTech α (quantizedCRSTech α A) =
      deaCRSTech (sigmaProdMap α ∘ A) ∩
        ((Set.univ.pi fun _ : Fin m ↦ Set.Ici (1 : ℝ)) ×ˢ
          (Set.univ.pi fun _ : Fin n ↦ Set.Ici (1 : ℝ))) := by
  ext ⟨u, v⟩; rw [mem_expTech_iff]; constructor
  · rintro ⟨⟨x, y⟩, hxy, heq⟩
    rw [mem_quantizedCRSTech_iff] at hxy
    rcases hxy with ⟨hx, hy, s, hs0, hspos, hle, hge⟩
    have hux : sigmaMap α x = u := by simpa [sigmaProdMap_fst] using congrArg Prod.fst heq
    have hvy : sigmaMap α y = v := by simpa [sigmaProdMap_snd] using congrArg Prod.snd heq
    subst hux; subst hvy
    have hu1 : ∀ i, 1 ≤ sigmaMap α x i := fun i ↦ Real.one_le_exp (mul_nonneg hα.le (hx i))
    have hv1 : ∀ j, 1 ≤ sigmaMap α y j := fun j ↦ Real.one_le_exp (mul_nonneg hα.le (hy j))
    refine ⟨⟨fun i ↦ zero_le_one.trans (hu1 i), fun j ↦ zero_le_one.trans (hv1 j),
      s, hs0, fun i ↦ ?_, fun j ↦ ?_⟩, ⟨fun i _ ↦ hu1 i, fun j _ ↦ hv1 j⟩⟩
    · exact (one_div_mul_log_le_iff_of_pos hα (sum_mul_exp_pos hs0 hspos _)).mp (hle i)
    · exact (le_one_div_mul_log_iff_of_pos hα (sum_mul_exp_pos hs0 hspos _)).mp (hge j)
  · rintro ⟨⟨_, _, s, hs0, hle, hge⟩, ⟨hu1, hv1⟩⟩
    have hu_pos : ∀ i, 0 < u i := fun i ↦ zero_lt_one.trans_le (hu1 i trivial)
    have hv_pos : ∀ j, 0 < v j := fun j ↦ zero_lt_one.trans_le (hv1 j trivial)
    have hex : ∃ s' : Fin l → ℝ, (∀ k, 0 ≤ s' k) ∧ (∃ k, 0 < s' k) ∧
        (∀ i, ∑ k, s' k * Real.exp (α * (A k).1 i) ≤ u i) ∧
        (∀ j, v j ≤ ∑ k, s' k * Real.exp (α * (A k).2 j)) := by
      by_cases hspos : ∃ k, 0 < s k
      · refine ⟨s, hs0, hspos, fun i ↦ ?_, fun j ↦ ?_⟩
        · simpa [sigmaProdMap_fst, sigmaMap_apply] using hle i
        · simpa [sigmaProdMap_snd, sigmaMap_apply] using hge j
      · push Not at hspos
        have hs_zero : ∀ k, s k = 0 := fun k ↦ le_antisymm (hspos k) (hs0 k)
        rcases hln with hl | hn
        · rcases Nat.eq_zero_or_pos n with rfl | hn
          · classical
            let k₀ : Fin l := ⟨0, hl⟩
            let c : ℝ := if hm : 0 < m then have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
              ⨅ i : Fin m, 1 / Real.exp (α * (A k₀).1 i) else 1
            have hc_pos : 0 < c := by
              dsimp only [c]; split_ifs with hm
              · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
                obtain ⟨i₁, hi₁⟩ := exists_eq_ciInf_of_finite
                  (f := fun i : Fin m ↦ 1 / Real.exp (α * (A k₀).1 i))
                rw [← hi₁]; exact div_pos zero_lt_one (Real.exp_pos _)
              · exact zero_lt_one
            refine ⟨fun k ↦ if k = k₀ then c else 0,
              fun k ↦ by dsimp only; split_ifs <;> [exact hc_pos.le; exact le_rfl],
              ⟨k₀, by simp [hc_pos]⟩, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp i.pos
            have hle1 : c ≤ 1 / Real.exp (α * (A k₀).1 i) := by
              dsimp only [c]; split_ifs with hm'; · exact ciInf_le (Set.finite_range _).bddBelow i
              · exact absurd i.pos hm'
            calc c * Real.exp (α * (A k₀).1 i) ≤ (1 / Real.exp (α * (A k₀).1 i)) *
                  Real.exp (α * (A k₀).1 i) :=
                  mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
              _ = 1 := one_div_mul_cancel (Real.exp_pos _).ne'
              _ ≤ u i := hu1 i trivial
          · have hv0 := hge ⟨0, hn⟩
            have hv1' : (1 : ℝ) ≤ v ⟨0, hn⟩ := hv1 ⟨0, hn⟩ trivial
            simp only [hs_zero, zero_mul, Finset.sum_const_zero] at hv0; linarith
        · have hv0 := hge ⟨0, hn⟩
          have hv1' : (1 : ℝ) ≤ v ⟨0, hn⟩ := hv1 ⟨0, hn⟩ trivial
          simp only [hs_zero, zero_mul, Finset.sum_const_zero] at hv0; linarith
    obtain ⟨s', hs'0, hs'pos, hle', hge'⟩ := hex
    refine ⟨sigmaProdInvMap α (u, v), ?_, sigmaProdMap_sigmaProdInvMap hα.ne' hu_pos hv_pos⟩
    rw [mem_quantizedCRSTech_iff]
    refine ⟨fun i ↦ mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg (hu1 i trivial)),
      fun j ↦ mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg (hv1 j trivial)),
      s', hs'0, hs'pos, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [one_div_mul_log_le_iff_of_pos hα (sum_mul_exp_pos hs'0 hs'pos _),
        sigmaProdInvMap_fst, sigmaInvMap_coord_local hα.ne' hu_pos i, ← mul_assoc,
        mul_one_div_cancel hα.ne', one_mul, Real.exp_log (hu_pos i)]
      exact hle' i
    · rw [le_one_div_mul_log_iff_of_pos hα (sum_mul_exp_pos hs'0 hs'pos _),
        sigmaProdInvMap_snd, sigmaInvMap_coord_local hα.ne' hv_pos j, ← mul_assoc,
        mul_one_div_cancel hα.ne', one_mul, Real.exp_log (hv_pos j)]
      exact hge' j

/-- Positive-$\alpha$ VRS input reduction (`EReal`): $\mathbb{D}_{\mathrm{in}}(x, y,
T_{\mathbb{Q}_\alpha, V}(A)) = -\frac{1}{\alpha}\ln E_{\mathrm{in}}(\sigma_\alpha(x),
\sigma_\alpha(y), T_V(\mathbf{e}^{\alpha A}))$. -/
theorem transInput_quantizedVRSTech_eq_farrellInput_ereal {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} (hA : ∀ k, (A k).1 ∈ nonnegOrthant m)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hy : y ∈ nonnegOrthant n) :
    transInput x y (quantizedVRSTech α A) = -((1 / α : ℝ) : EReal) *
      erealLog (farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A))) := by
  rw [transInput_eq_neg_div_erealLog_farrellInput hα]
  congr 2; apply le_antisymm
  · refine le_sInf fun r ⟨lam, hlam, hr, hmem⟩ ↦ hr ▸ farrellInput_le_of_mem hlam ?_
    rw [expTech_quantizedVRSTech_eq hα]; refine ⟨hmem, ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩⟩
    · obtain ⟨_, _, s, hs0, hs1, hle, _⟩ := hmem
      have h1 : 1 ≤ ∑ k, s k * Real.exp (α * (A k).1 i) := calc
        1 = ∑ k, s k * 1 := by simp [hs1]
        _ ≤ ∑ k, s k * Real.exp (α * (A k).1 i) := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hα.le (hA k i))) (hs0 k)
      exact h1.trans (by simpa [sigmaProdMap_fst, sigmaMap_apply] using hle i)
    · exact Real.one_le_exp (mul_nonneg hα.le (hy j))
  · exact farrellInput_anti_tech _ _
      (by rw [expTech_quantizedVRSTech_eq hα]; exact Set.inter_subset_left)

/-- Positive-$\alpha$ VRS input reduction (real-valued). -/
theorem transInput_quantizedVRSTech_eq_farrellInput {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    (hm : 1 ≤ m) {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} (hA : ∀ k, (A k).1 ∈ nonnegOrthant m)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hmem : (x, y) ∈ quantizedVRSTech α A) :
    (transInput x y (quantizedVRSTech α A)).toReal = -(1 / α) * Real.log
      (farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A))).toReal := by
  have : IsProductionTech (quantizedVRSTech α A) := isProductionTech_quantizedVRSTech hα.ne' A
  have hy_nn : y ∈ nonnegOrthant n := by rw [mem_quantizedVRSTech_iff] at hmem; exact hmem.2.1
  have heq_f : farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A)) =
      farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α (quantizedVRSTech α A)) := by
    apply le_antisymm
    · exact farrellInput_anti_tech _ _
        (by rw [expTech_quantizedVRSTech_eq hα]; exact Set.inter_subset_left)
    · refine le_sInf fun r ⟨lam, hlam, hr, hm'⟩ ↦ hr ▸ farrellInput_le_of_mem hlam ?_
      rw [expTech_quantizedVRSTech_eq hα]; refine ⟨hm', ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩⟩
      · obtain ⟨_, _, s, hs0, hs1, hle, _⟩ := hm'
        calc (1 : ℝ) = ∑ k, s k * 1 := by simp [hs1]
          _ ≤ ∑ k, s k * Real.exp (α * (A k).1 i) := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hα.le (hA k i))) (hs0 k)
          _ ≤ lam * sigmaMap α x i := by
              simpa [sigmaProdMap_fst, sigmaMap_apply] using hle i
      · exact Real.one_le_exp (mul_nonneg hα.le (hy_nn j))
  rw [heq_f]; exact transInput_toReal_eq_of_mem hm hα hmem

private lemma farrellOutput_expTech_eq_dea {m n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : Fin m → ℝ} {y : Fin n → ℝ} {T D : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hmem : (x, y) ∈ T) (hx : x ∈ nonnegOrthant m) (hy : y ∈ nonnegOrthant n)
    (hEq : expTech α T = D ∩ ((Set.univ.pi fun _ : Fin m ↦ Set.Ici (1 : ℝ)) ×ˢ
      (Set.univ.pi fun _ : Fin n ↦ Set.Ici (1 : ℝ)))) :
    farrellOutput (sigmaMap α x) (sigmaMap α y) (expTech α T) =
      farrellOutput (sigmaMap α x) (sigmaMap α y) D := by
  apply le_antisymm
  · exact farrellOutput_mono_tech _ _ (by rw [hEq]; exact Set.inter_subset_left)
  · have h1 : (1 : ENNReal) ≤ farrellOutput (sigmaMap α x) (sigmaMap α y) (expTech α T) :=
      one_le_farrellOutput_of_mem ((sigmaProdMap_mem_expTech_iff hα.ne').mpr hmem)
    refine sSup_le fun r ⟨theta, _, hr, hm'⟩ ↦ hr ▸ ?_
    rcases le_or_gt theta 1 with hle1 | hgt1
    · exact (ENNReal.ofReal_le_one.mpr hle1).trans h1
    · refine le_farrellOutput_of_mem (zero_le_one.trans hgt1.le) ?_
      rw [hEq]; refine ⟨hm', ⟨fun i _ ↦ Real.one_le_exp (mul_nonneg hα.le (hx i)),
        fun j _ ↦ ?_⟩⟩
      calc (1 : ℝ) ≤ theta := hgt1.le
        _ = theta * 1 := (mul_one theta).symm
        _ ≤ theta * sigmaMap α y j := mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg hα.le (hy j))) (zero_le_one.trans hgt1.le)

/-- Positive-$\alpha$ VRS output reduction (`EReal`): $\mathbb{D}_{\mathrm{out}}(x, y,
T_{\mathbb{Q}_\alpha, V}(A)) = +\frac{1}{\alpha}\ln E_{\mathrm{out}}(\sigma_\alpha(x),
\sigma_\alpha(y), T_V(\mathbf{e}^{\alpha A}))$. -/
theorem transOutput_quantizedVRSTech_eq_farrellOutput_ereal {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    transOutput x y (quantizedVRSTech α A) = ((1 / α : ℝ) : EReal) *
      erealLog (farrellOutput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A))) := by
  have hxy := hmem; rw [mem_quantizedVRSTech_iff] at hxy
  rw [transOutput_eq_div_erealLog_farrellOutput hα,
    farrellOutput_expTech_eq_dea hα hmem hxy.1 hxy.2.1 (expTech_quantizedVRSTech_eq hα A)]

/-- Positive-$\alpha$ VRS output reduction (real-valued, with $+1/\alpha$ sign). -/
theorem transOutput_quantizedVRSTech_eq_farrellOutput {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    (hn : 1 ≤ n) {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    (transOutput x y (quantizedVRSTech α A)).toReal = (1 / α) * Real.log
      (farrellOutput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A))).toReal := by
  have : IsProductionTech (quantizedVRSTech α A) := isProductionTech_quantizedVRSTech hα.ne' A
  have hxy := hmem; rw [mem_quantizedVRSTech_iff] at hxy
  rw [← farrellOutput_expTech_eq_dea hα hmem hxy.1 hxy.2.1 (expTech_quantizedVRSTech_eq hα A)]
  exact transOutput_toReal_eq_of_mem hn hα hmem

/-- Positive-$\alpha$ CRS output reduction (`EReal`), with $+1/\alpha$ sign. -/
theorem transOutput_quantizedCRSTech_eq_farrellOutput_ereal {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedCRSTech α A) :
    transOutput x y (quantizedCRSTech α A) = ((1 / α : ℝ) : EReal) *
      erealLog (farrellOutput (sigmaMap α x) (sigmaMap α y) (deaCRSTech (sigmaProdMap α ∘ A))) := by
  have hxy := hmem; rw [mem_quantizedCRSTech_iff] at hxy
  have ⟨hx_nn, hy_nn, _, _, ⟨k₀, _⟩, _⟩ := hxy
  rw [transOutput_eq_div_erealLog_farrellOutput hα,
    farrellOutput_expTech_eq_dea hα hmem hx_nn hy_nn
      (expTech_quantizedCRSTech_eq hα (Or.inl k₀.pos) A)]

/-- Positive-$\alpha$ CRS output reduction (real-valued, with $+1/\alpha$ sign). -/
theorem transOutput_quantizedCRSTech_eq_farrellOutput {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hmem : (x, y) ∈ quantizedCRSTech α A) :
    (transOutput x y (quantizedCRSTech α A)).toReal = (1 / α) * Real.log
      (farrellOutput (sigmaMap α x) (sigmaMap α y) (deaCRSTech (sigmaProdMap α ∘ A))).toReal := by
  have : IsProductionTech (quantizedCRSTech α A) := isProductionTech_quantizedCRSTech hα.ne' hm A
  have hxy := hmem; rw [mem_quantizedCRSTech_iff] at hxy
  have ⟨hx_nn, hy_nn, _, _, ⟨k₀, _⟩, _⟩ := hxy
  rw [← farrellOutput_expTech_eq_dea hα hmem hx_nn hy_nn
    (expTech_quantizedCRSTech_eq hα (Or.inl k₀.pos) A)]
  exact transOutput_toReal_eq_of_mem hn hα hmem

private lemma farrellInput_expTech_crs_eq_max {l m n : ℕ} {α : ℝ} (hα : 0 < α) (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedCRSTech α A) :
    farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α (quantizedCRSTech α A)) =
      max (farrellInput (sigmaMap α x) (sigmaMap α y) (deaCRSTech (sigmaProdMap α ∘ A)))
        (ENNReal.ofReal (⨆ i : Fin m, Real.exp (-α * x i))) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hxy := hmem; rw [mem_quantizedCRSTech_iff] at hxy
  have ⟨_, hy_nn, _, _, ⟨k₀, _⟩, _⟩ := hxy
  have hEq := expTech_quantizedCRSTech_eq hα (Or.inl k₀.pos) A
  let lam₁ : ℝ := ⨆ i : Fin m, Real.exp (-α * x i)
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le (Real.exp_pos _)
    (le_ciSup (f := fun i : Fin m ↦ Real.exp (-α * x i))
      (Set.finite_range _).bddAbove (⟨0, hm⟩ : Fin m))
  have hlam₁_ge : ∀ i, 1 ≤ lam₁ * sigmaMap α x i := fun i ↦ by
    have hle : Real.exp (-α * x i) ≤ lam₁ := le_ciSup
      (f := fun i : Fin m ↦ Real.exp (-α * x i)) (Set.finite_range _).bddAbove i
    calc (1 : ℝ) = Real.exp (-α * x i) * Real.exp (α * x i) := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      _ ≤ lam₁ * sigmaMap α x i := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine le_antisymm ?_ (max_le
    (farrellInput_anti_tech _ _ (by rw [hEq]; exact Set.inter_subset_left))
    (le_sInf fun r ⟨lam, hlam, hr, hm'⟩ ↦ ?_))
  · rcases le_or_gt (farrellInput (sigmaMap α x) (sigmaMap α y) (deaCRSTech (sigmaProdMap α ∘ A)))
        (ENNReal.ofReal lam₁) with hle | hgt
    · rw [max_eq_right hle]
      have h_mem_lam₁ : ∀ ε : ℝ, 0 < ε →
          ((fun i ↦ (lam₁ + ε) * sigmaMap α x i), sigmaMap α y) ∈
            expTech α (quantizedCRSTech α A) := fun ε hε ↦ by
        have hlt' : farrellInput (sigmaMap α x) (sigmaMap α y) (deaCRSTech (sigmaProdMap α ∘ A)) <
            ENNReal.ofReal (lam₁ + ε) := lt_of_le_of_lt hle
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
        obtain ⟨_, ⟨lam, _, rfl, hm_dea⟩, hq⟩ := sInf_lt_iff.mp hlt'
        rw [mem_deaCRSTech_iff] at hm_dea
        obtain ⟨_, _, s, hs0, hle_s, hge_s⟩ := hm_dea
        have hlam_lt : lam < lam₁ + ε := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hq
        rw [hEq]; refine ⟨⟨fun i ↦ mul_nonneg (by linarith) (Real.exp_pos _).le,
          fun j ↦ (Real.exp_pos _).le, s, hs0, fun i ↦ (hle_s i).trans (mul_le_mul_of_nonneg_right
            hlam_lt.le (Real.exp_pos _).le), hge_s⟩, ⟨fun i _ ↦ ?_, fun j _ ↦
          Real.one_le_exp (mul_nonneg hα.le (hy_nn j))⟩⟩
        calc (1 : ℝ) ≤ lam₁ * sigmaMap α x i := hlam₁_ge i
          _ ≤ (lam₁ + ε) * sigmaMap α x i := mul_le_mul_of_nonneg_right (by linarith)
              (Real.exp_pos _).le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      calc farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α (quantizedCRSTech α A))
          ≤ ENNReal.ofReal (lam₁ + ε) :=
            farrellInput_le_of_mem (by linarith) (h_mem_lam₁ ε hε_pos)
        _ ≤ ENNReal.ofReal lam₁ + ε := by
            rw [ENNReal.ofReal_add hlam₁_pos.le hε_pos.le, ENNReal.ofReal_coe_nnreal]
    · rw [max_eq_left hgt.le, farrellInput_def]
      refine le_sInf fun r ⟨lam, hlam, hr, hm'⟩ ↦ hr ▸ ?_
      have hlam_gt : lam₁ < lam := by
        by_contra hle; push Not at hle
        exact absurd (farrellInput_le_of_mem hlam hm') (not_le_of_gt (lt_of_le_of_lt
          (ENNReal.ofReal_le_ofReal hle) hgt))
      refine farrellInput_le_of_mem hlam ?_
      rw [hEq]; refine ⟨hm', ⟨fun i _ ↦ ?_, fun j _ ↦ Real.one_le_exp (mul_nonneg hα.le (hy_nn j))⟩⟩
      calc (1 : ℝ) ≤ lam₁ * sigmaMap α x i := hlam₁_ge i
        _ ≤ lam * sigmaMap α x i := mul_le_mul_of_nonneg_right hlam_gt.le (Real.exp_pos _).le
  · subst hr; rw [hEq] at hm'
    obtain ⟨_, hu1, _⟩ := hm'
    obtain ⟨i₁, hi₁⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin m ↦ Real.exp (-α * x i))
    have h1 : (1 : ℝ) ≤ lam * Real.exp (α * x i₁) := hu1 i₁ trivial
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hi₁]
    calc Real.exp (-α * x i₁) = 1 * Real.exp (-α * x i₁) := (one_mul _).symm
      _ ≤ (lam * Real.exp (α * x i₁)) * Real.exp (-α * x i₁) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = lam := by rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- Positive-$\alpha$ CRS input reduction (`EReal`), incorporating the $\inf_i x_i$ nonnegativity
cap from $\mathbb{R}_+^m$. -/
theorem transInput_quantizedCRSTech_eq_min_farrellInput_ereal {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    (hm : 1 ≤ m) {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedCRSTech α A) :
    transInput x y (quantizedCRSTech α A) =
      min (-((1 / α : ℝ) : EReal) * erealLog (farrellInput (sigmaMap α x) (sigmaMap α y)
        (deaCRSTech (sigmaProdMap α ∘ A)))) ((⨅ i, x i : ℝ) : EReal) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hc : 0 < 1 / α := one_div_pos.mpr hα
  rw [transInput_eq_neg_div_erealLog_farrellInput hα, farrellInput_expTech_crs_eq_max hα hm hmem]
  obtain ⟨i₁, hi₁⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin m ↦ Real.exp (-α * x i))
  have hlog_eq : -((1 / α : ℝ) : EReal) *
      erealLog (ENNReal.ofReal (⨆ i : Fin m, Real.exp (-α * x i))) = ((⨅ i, x i : ℝ) : EReal) := by
    have hsup_pos : 0 < ⨆ i : Fin m, Real.exp (-α * x i) := hi₁ ▸ Real.exp_pos _
    rw [erealLog_ofReal hsup_pos, ← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    have hinf_neg : (⨆ i : Fin m, Real.exp (-α * x i)) = Real.exp (-α * ⨅ i : Fin m, x i) := by
      refine le_antisymm (ciSup_le fun i ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (ciInf_le (Set.finite_range _).bddBelow i) (neg_nonpos.mpr hα.le))) ?_
      obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin m ↦ x i)
      rw [← hi₀]; exact le_ciSup (f := fun i : Fin m ↦ Real.exp (-α * x i))
        (Set.finite_range _).bddAbove i₀
    rw [hinf_neg, Real.log_exp]; field_simp [hα.ne']
  set F := farrellInput (sigmaMap α x) (sigmaMap α y) (deaCRSTech (sigmaProdMap α ∘ A))
  set M := ENNReal.ofReal (⨆ i : Fin m, Real.exp (-α * x i))
  rw [← hlog_eq]
  rcases le_or_gt F M with hle | hgt
  · rw [max_eq_right hle, min_eq_right (ereal_neg_coe_mul_le hc (erealLog_mono hle))]
  · rw [max_eq_left hgt.le, min_eq_left (ereal_neg_coe_mul_le hc (erealLog_mono hgt.le))]

/-- Positive-$\alpha$ CRS input reduction (real-valued), incorporating the $\inf_i x_i$
nonnegativity cap from $\mathbb{R}_+^m$. -/
theorem transInput_quantizedCRSTech_eq_min_farrellInput {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hmem : (x, y) ∈ quantizedCRSTech α A) :
    (transInput x y (quantizedCRSTech α A)).toReal =
      min (-(1 / α) * Real.log (farrellInput (sigmaMap α x) (sigmaMap α y)
        (deaCRSTech (sigmaProdMap α ∘ A))).toReal) (⨅ i, x i) := by
  have : IsProductionTech (quantizedCRSTech α A) := isProductionTech_quantizedCRSTech hα.ne' hm A
  have hxy := hmem; rw [mem_quantizedCRSTech_iff] at hxy
  have ⟨_, hy_nn, _, _, ⟨k₀, _⟩, _⟩ := hxy
  set F := farrellInput (sigmaMap α x) (sigmaMap α y) (deaCRSTech (sigmaProdMap α ∘ A))
  have hF_le1 : F ≤ 1 := by
    have h1 := (expTech_quantizedCRSTech_eq hα (Or.inl k₀.pos) A).subset
      ((sigmaProdMap_mem_expTech_iff hα.ne').mpr hmem)
    exact farrellInput_le_one_of_mem h1.1
  have hF_ntop : F ≠ ⊤ := (lt_of_le_of_lt hF_le1 ENNReal.one_lt_top).ne
  have hF_nzero : F ≠ 0 := by
    intro hz
    let i₀ : Fin m := ⟨0, hm⟩; let j₀ : Fin n := ⟨0, hn⟩
    have : Nonempty (Fin l) := ⟨k₀⟩
    let c : ℝ := ⨅ k : Fin l, Real.exp (α * (A k).1 i₀) / Real.exp (α * (A k).2 j₀)
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite
      (f := fun k : Fin l ↦ Real.exp (α * (A k).1 i₀) / Real.exp (α * (A k).2 j₀))
    have hc_pos : 0 < c := by
      dsimp only [c]; rw [← hk₁]; exact div_pos (Real.exp_pos _) (Real.exp_pos _)
    let eps : ℝ := c * Real.exp (-α * x i₀)
    have heps_pos : 0 < eps := mul_pos hc_pos (Real.exp_pos _)
    have hlt : F < ENNReal.ofReal eps := by rw [hz]; exact ENNReal.ofReal_pos.mpr heps_pos
    obtain ⟨_, ⟨lam, hlam, rfl, _, _, s, hs0, hle, hge⟩, hqlt⟩ := sInf_lt_iff.mp hlt
    have hlam_lt : lam < eps := (ENNReal.ofReal_lt_ofReal_iff heps_pos).mp hqlt
    have h1 : 1 ≤ ∑ k, s k * Real.exp (α * (A k).2 j₀) :=
      (Real.one_le_exp (mul_nonneg hα.le (hy_nn j₀))).trans
        (by simpa [sigmaProdMap_snd, sigmaMap_apply] using hge j₀)
    have hc_le : ∀ k, c * Real.exp (α * (A k).2 j₀) ≤ Real.exp (α * (A k).1 i₀) := fun k ↦
      (le_div_iff₀ (Real.exp_pos _)).mp (ciInf_le (Set.finite_range _).bddBelow k)
    have h2 : c ≤ lam * Real.exp (α * x i₀) := calc
      c ≤ c * ∑ k, s k * Real.exp (α * (A k).2 j₀) := le_mul_of_one_le_right hc_pos.le h1
      _ = ∑ k, s k * (c * Real.exp (α * (A k).2 j₀)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k, s k * Real.exp (α * (A k).1 i₀) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hc_le k) (hs0 k)
      _ ≤ lam * Real.exp (α * x i₀) := by simpa [sigmaProdMap_fst, sigmaMap_apply] using hle i₀
    have h3 : eps ≤ lam := by
      calc eps = c * Real.exp (-α * x i₀) := rfl
        _ ≤ (lam * Real.exp (α * x i₀)) * Real.exp (-α * x i₀) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = lam := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hmin_coe (a b : ℝ) : (min (a : EReal) (b : EReal)).toReal = min a b := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left (EReal.coe_le_coe_iff.mpr hab), min_eq_left hab, EReal.toReal_coe]
    · rw [min_eq_right (EReal.coe_le_coe_iff.mpr hba), min_eq_right hba, EReal.toReal_coe]
  rw [transInput_quantizedCRSTech_eq_min_farrellInput_ereal hα hm hmem,
    erealLog_of_ne_zero_ne_top hF_nzero hF_ntop, ← EReal.coe_neg, ← EReal.coe_mul, hmin_coe]

private lemma sigmaMap_mem_deaVRSTech_of_mem {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    (sigmaMap α x, sigmaMap α y) ∈ deaVRSTech (sigmaProdMap α ∘ A) := by
  have hmem_exp : sigmaProdMap α (x, y) ∈ expTech α (quantizedVRSTech α A) :=
    (sigmaProdMap_mem_expTech_iff hα.ne').mpr hmem
  rw [expTech_quantizedVRSTech_eq hα A] at hmem_exp
  exact hmem_exp.1

private lemma mem_lpSet_iff_deaVRSTech {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    (0 ≤ lam ∧ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, ∑ k, s k * Real.exp (α * (A k).1 i) ≤ lam * Real.exp (α * x i)) ∧
        (∀ j, Real.exp (α * y j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j))) ↔
      (0 ≤ lam ∧ ((fun i ↦ lam * sigmaMap α x i), sigmaMap α y) ∈
        deaVRSTech (sigmaProdMap α ∘ A)) := by
  constructor
  · rintro ⟨hlam, s, hs0, hs1, hle, hge⟩
    refine ⟨hlam, fun i ↦ mul_nonneg hlam (Real.exp_pos _).le,
      fun j ↦ (Real.exp_pos _).le, s, hs0, hs1, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [Function.comp_apply, sigmaProdMap_fst, sigmaMap_apply] using hle i
    · simpa [Function.comp_apply, sigmaProdMap_snd, sigmaMap_apply] using hge j
  · rintro ⟨hlam, _, _, s, hs0, hs1, hle, hge⟩
    refine ⟨hlam, s, hs0, hs1, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [Function.comp_apply, sigmaProdMap_fst, sigmaMap_apply] using hle i
    · simpa [Function.comp_apply, sigmaProdMap_snd, sigmaMap_apply] using hge j

private lemma farrellInput_deaVRSTech_eq_ofReal_lp {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    let S : Set ℝ :=
      {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, ∑ k, s k * Real.exp (α * (A k).1 i) ≤ lam * Real.exp (α * x i)) ∧
        (∀ j, Real.exp (α * y j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j))}
    0 ≤ sInf S ∧
      farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A)) =
        ENNReal.ofReal (sInf S) := by
  intro S
  have hmem_dea := sigmaMap_mem_deaVRSTech_of_mem hα hmem
  have h1_mem : (1 : ℝ) ∈ S :=
    (mem_lpSet_iff_deaVRSTech α A x y 1).mpr ⟨zero_le_one, by simpa only [one_mul] using hmem_dea⟩
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hl ↦ hl.1⟩
  refine ⟨le_csInf hS_ne fun _ hl ↦ hl.1, ?_⟩
  set F := farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A))
  have hF_ntop : F ≠ ⊤ :=
    (lt_of_le_of_lt (farrellInput_le_one_of_mem hmem_dea) ENNReal.one_lt_top).ne
  refine le_antisymm ?_ ?_
  · have hF_le_sInf : F.toReal ≤ sInf S := by
      refine le_csInf hS_ne fun lam hlam_mem ↦ ?_
      obtain ⟨hlam0, hlam_dea⟩ := (mem_lpSet_iff_deaVRSTech α A x y lam).mp hlam_mem
      have hle_enn : F ≤ ENNReal.ofReal lam := farrellInput_le_of_mem hlam0 hlam_dea
      simpa [ENNReal.toReal_ofReal hlam0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    calc F = ENNReal.ofReal F.toReal := (ENNReal.ofReal_toReal hF_ntop).symm
      _ ≤ ENNReal.ofReal (sInf S) := ENNReal.ofReal_le_ofReal hF_le_sInf
  · dsimp only [F]; rw [farrellInput_def]
    refine le_sInf fun r ⟨lam, hlam, hr, hrmem⟩ ↦ ?_
    exact hr ▸ ENNReal.ofReal_le_ofReal
      (csInf_le hS_bdd ((mem_lpSet_iff_deaVRSTech α A x y lam).mpr ⟨hlam, hrmem⟩))

private lemma lp_inf_pos_quantizedVRSTech_general {l m n : ℕ} {α : ℝ} (hα : 0 < α) (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    let S : Set ℝ :=
      {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, ∑ k, s k * Real.exp (α * (A k).1 i) ≤ lam * Real.exp (α * x i)) ∧
        (∀ j, Real.exp (α * y j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j))}
    0 < sInf S := by
  intro S
  have hmem_dea := sigmaMap_mem_deaVRSTech_of_mem hα hmem
  have h1_mem : (1 : ℝ) ∈ S :=
    (mem_lpSet_iff_deaVRSTech α A x y 1).mpr ⟨zero_le_one, by simpa only [one_mul] using hmem_dea⟩
  have hxy := hmem; rw [mem_quantizedVRSTech_iff] at hxy
  obtain ⟨_, _, s₀, hs₀0, hs₀1, _, _⟩ := hxy
  obtain ⟨k₀, _⟩ := exists_pos_of_sum_eq_one hs₀0 hs₀1
  have : Nonempty (Fin l) := ⟨k₀⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let c : ℝ := ⨅ k : Fin l, Real.exp (α * (A k).1 i₀)
  obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k : Fin l ↦ Real.exp (α * (A k).1 i₀))
  have hc_pos : 0 < c := by dsimp only [c]; rw [← hk₁]; exact Real.exp_pos _
  refine lt_of_lt_of_le (mul_pos hc_pos (Real.exp_pos (-α * x i₀)))
    (le_csInf ⟨1, h1_mem⟩ fun lam hlam ↦ ?_)
  obtain ⟨_, s, hs0, hs1, hle, _⟩ := hlam
  have h_c_le : c ≤ lam * Real.exp (α * x i₀) := calc
    c = (∑ k, s k) * c := by rw [hs1, one_mul]
    _ = ∑ k, s k * c := Finset.sum_mul _ _ _
    _ ≤ ∑ k, s k * Real.exp (α * (A k).1 i₀) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range _).bddBelow k) (hs0 k)
    _ ≤ lam * Real.exp (α * x i₀) := hle i₀
  calc c * Real.exp (-α * x i₀)
      ≤ (lam * Real.exp (α * x i₀)) * Real.exp (-α * x i₀) :=
        mul_le_mul_of_nonneg_right h_c_le (Real.exp_pos _).le
    _ = lam := by rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

private lemma farrellInput_expTech_vrs_eq_max {l m n : ℕ} {α : ℝ} (hα : 0 < α) (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α (quantizedVRSTech α A)) =
      max (farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A)))
        (ENNReal.ofReal (⨆ i : Fin m, Real.exp (-α * x i))) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hxy := hmem; rw [mem_quantizedVRSTech_iff] at hxy
  have hy_nn : y ∈ nonnegOrthant n := hxy.2.1
  have hEq := expTech_quantizedVRSTech_eq hα A
  let lam₁ : ℝ := ⨆ i : Fin m, Real.exp (-α * x i)
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le (Real.exp_pos _)
    (le_ciSup (f := fun i : Fin m ↦ Real.exp (-α * x i))
      (Set.finite_range _).bddAbove (⟨0, hm⟩ : Fin m))
  have hlam₁_ge : ∀ i, 1 ≤ lam₁ * sigmaMap α x i := fun i ↦ by
    have hle : Real.exp (-α * x i) ≤ lam₁ := le_ciSup
      (f := fun i : Fin m ↦ Real.exp (-α * x i)) (Set.finite_range _).bddAbove i
    calc (1 : ℝ) = Real.exp (-α * x i) * Real.exp (α * x i) := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      _ ≤ lam₁ * sigmaMap α x i := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine le_antisymm ?_ (max_le
    (farrellInput_anti_tech _ _ (by rw [hEq]; exact Set.inter_subset_left))
    (le_sInf fun r ⟨lam, hlam, hr, hm'⟩ ↦ ?_))
  · rcases le_or_gt (farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A)))
        (ENNReal.ofReal lam₁) with hle | hgt
    · rw [max_eq_right hle]
      have h_mem_lam₁ : ∀ ε : ℝ, 0 < ε →
          ((fun i ↦ (lam₁ + ε) * sigmaMap α x i), sigmaMap α y) ∈
            expTech α (quantizedVRSTech α A) := fun ε hε ↦ by
        have hlt' : farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A)) <
            ENNReal.ofReal (lam₁ + ε) := lt_of_le_of_lt hle
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
        obtain ⟨_, ⟨lam, _, rfl, hm_dea⟩, hq⟩ := sInf_lt_iff.mp hlt'
        obtain ⟨_, _, s, hs0, hs1, hle_s, hge_s⟩ := hm_dea
        have hlam_lt : lam < lam₁ + ε := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hq
        rw [hEq]; refine ⟨⟨fun i ↦ mul_nonneg (by linarith) (Real.exp_pos _).le,
          fun j ↦ (Real.exp_pos _).le, s, hs0, hs1,
          fun i ↦ (hle_s i).trans (mul_le_mul_of_nonneg_right hlam_lt.le (Real.exp_pos _).le),
          hge_s⟩, ⟨fun i _ ↦ ?_, fun j _ ↦ Real.one_le_exp (mul_nonneg hα.le (hy_nn j))⟩⟩
        calc (1 : ℝ) ≤ lam₁ * sigmaMap α x i := hlam₁_ge i
          _ ≤ (lam₁ + ε) * sigmaMap α x i := mul_le_mul_of_nonneg_right (by linarith)
              (Real.exp_pos _).le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      calc farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α (quantizedVRSTech α A))
          ≤ ENNReal.ofReal (lam₁ + ε) :=
            farrellInput_le_of_mem (by linarith) (h_mem_lam₁ ε hε_pos)
        _ ≤ ENNReal.ofReal lam₁ + ε := by
            rw [ENNReal.ofReal_add hlam₁_pos.le hε_pos.le, ENNReal.ofReal_coe_nnreal]
    · rw [max_eq_left hgt.le, farrellInput_def]
      refine le_sInf fun r ⟨lam, hlam, hr, hm'⟩ ↦ hr ▸ ?_
      have hlam_gt : lam₁ < lam := by
        by_contra hle; push Not at hle
        exact absurd (farrellInput_le_of_mem hlam hm') (not_le_of_gt (lt_of_le_of_lt
          (ENNReal.ofReal_le_ofReal hle) hgt))
      refine farrellInput_le_of_mem hlam ?_
      rw [hEq]; refine ⟨hm', ⟨fun i _ ↦ ?_, fun j _ ↦ Real.one_le_exp (mul_nonneg hα.le (hy_nn j))⟩⟩
      calc (1 : ℝ) ≤ lam₁ * sigmaMap α x i := hlam₁_ge i
        _ ≤ lam * sigmaMap α x i := mul_le_mul_of_nonneg_right hlam_gt.le (Real.exp_pos _).le
  · subst hr; rw [hEq] at hm'
    obtain ⟨_, hu1, _⟩ := hm'
    obtain ⟨i₁, hi₁⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin m ↦ Real.exp (-α * x i))
    have h1 : (1 : ℝ) ≤ lam * Real.exp (α * x i₁) := hu1 i₁ trivial
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hi₁]
    calc Real.exp (-α * x i₁) = 1 * Real.exp (-α * x i₁) := (one_mul _).symm
      _ ≤ (lam * Real.exp (α * x i₁)) * Real.exp (-α * x i₁) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = lam := by rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- Positive-$\alpha$ VRS input reduction (`EReal`) for arbitrary $A \subset \mathbb{R}^{m+n}$,
incorporating the $\inf_i x_i$ nonnegativity cap from $\mathbb{R}_+^m$. -/
theorem transInput_quantizedVRSTech_eq_min_farrellInput_ereal {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    (hm : 1 ≤ m) {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    transInput x y (quantizedVRSTech α A) =
      min (-((1 / α : ℝ) : EReal) * erealLog (farrellInput (sigmaMap α x) (sigmaMap α y)
        (deaVRSTech (sigmaProdMap α ∘ A)))) ((⨅ i, x i : ℝ) : EReal) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hc : 0 < 1 / α := one_div_pos.mpr hα
  rw [transInput_eq_neg_div_erealLog_farrellInput hα, farrellInput_expTech_vrs_eq_max hα hm hmem]
  obtain ⟨i₁, hi₁⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin m ↦ Real.exp (-α * x i))
  have hlog_eq : -((1 / α : ℝ) : EReal) *
      erealLog (ENNReal.ofReal (⨆ i : Fin m, Real.exp (-α * x i))) = ((⨅ i, x i : ℝ) : EReal) := by
    have hsup_pos : 0 < ⨆ i : Fin m, Real.exp (-α * x i) := hi₁ ▸ Real.exp_pos _
    rw [erealLog_ofReal hsup_pos, ← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    have hinf_neg : (⨆ i : Fin m, Real.exp (-α * x i)) = Real.exp (-α * ⨅ i : Fin m, x i) := by
      refine le_antisymm (ciSup_le fun i ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (ciInf_le (Set.finite_range _).bddBelow i) (neg_nonpos.mpr hα.le))) ?_
      obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin m ↦ x i)
      rw [← hi₀]; exact le_ciSup (f := fun i : Fin m ↦ Real.exp (-α * x i))
        (Set.finite_range _).bddAbove i₀
    rw [hinf_neg, Real.log_exp]; field_simp [hα.ne']
  set F := farrellInput (sigmaMap α x) (sigmaMap α y) (deaVRSTech (sigmaProdMap α ∘ A))
  set M := ENNReal.ofReal (⨆ i : Fin m, Real.exp (-α * x i))
  rw [← hlog_eq]
  rcases le_or_gt F M with hle | hgt
  · rw [max_eq_right hle, min_eq_right (ereal_neg_coe_mul_le hc (erealLog_mono hle))]
  · rw [max_eq_left hgt.le, min_eq_left (ereal_neg_coe_mul_le hc (erealLog_mono hgt.le))]

/-- Positive-$\alpha$ VRS input reduction (real-valued) for arbitrary $A \subset \mathbb{R}^{m+n}$,
incorporating the $\inf_i x_i$ nonnegativity cap from $\mathbb{R}_+^m$. -/
theorem transInput_quantizedVRSTech_eq_min_farrellInput {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    (hm : 1 ≤ m) {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    (transInput x y (quantizedVRSTech α A)).toReal =
      min (-(1 / α) * Real.log (farrellInput (sigmaMap α x) (sigmaMap α y)
        (deaVRSTech (sigmaProdMap α ∘ A))).toReal) (⨅ i, x i) := by
  obtain ⟨_, hF_eq⟩ := farrellInput_deaVRSTech_eq_ofReal_lp hα hmem
  have hS_pos := lp_inf_pos_quantizedVRSTech_general hα hm hmem
  dsimp only at hS_pos
  have hmin_coe (a b : ℝ) : (min (a : EReal) (b : EReal)).toReal = min a b := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left (EReal.coe_le_coe_iff.mpr hab), min_eq_left hab, EReal.toReal_coe]
    · rw [min_eq_right (EReal.coe_le_coe_iff.mpr hba), min_eq_right hba, EReal.toReal_coe]
  rw [transInput_quantizedVRSTech_eq_min_farrellInput_ereal hα hm hmem, hF_eq,
    erealLog_ofReal hS_pos, ENNReal.toReal_ofReal hS_pos.le,
    ← EReal.coe_neg, ← EReal.coe_mul, hmin_coe]

/-- General linear-programming characterization of the positive-$\alpha$ VRS input translation
distance for arbitrary $A \subset \mathbb{R}^{m+n}$, incorporating the $\inf_i x_i$ cap. -/
theorem transInput_quantizedVRSTech_eq_min_lp {l m n : ℕ} {α : ℝ} (hα : 0 < α) (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    let S : Set ℝ :=
      {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, ∑ k, s k * Real.exp (α * (A k).1 i) ≤ lam * Real.exp (α * x i)) ∧
        (∀ j, Real.exp (α * y j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j))}
    (transInput x y (quantizedVRSTech α A)).toReal =
      min (-(1 / α) * Real.log (sInf S)) (⨅ i, x i) := by
  intro S
  obtain ⟨hS_nn, hF_eq⟩ := farrellInput_deaVRSTech_eq_ofReal_lp hα hmem
  rw [transInput_quantizedVRSTech_eq_min_farrellInput hα hm hmem, hF_eq,
    ENNReal.toReal_ofReal hS_nn]

/-- Linear-programming characterization of the positive-$\alpha$ VRS input translation
distance when input observations are nonnegative: $\mathbb{D}_{\mathrm{in}}(x, y,
T_{\mathbb{Q}_\alpha, V}(A)) = -\frac{1}{\alpha}\ln \inf\{\lambda \ge 0 : \exists s \ge 0,\
\sum_k s_k = 1,\ \sum_k s_k \mathbf{e}^{\alpha x_k} \le \lambda \mathbf{e}^{\alpha x},\
\mathbf{e}^{\alpha y} \le \sum_k s_k \mathbf{e}^{\alpha y_k}\}$. -/
theorem transInput_quantizedVRSTech_eq_lp {l m n : ℕ} {α : ℝ} (hα : 0 < α) (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} (hA : ∀ k, (A k).1 ∈ nonnegOrthant m)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hmem : (x, y) ∈ quantizedVRSTech α A) :
    let S : Set ℝ :=
      {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, ∑ k, s k * Real.exp (α * (A k).1 i) ≤ lam * Real.exp (α * x i)) ∧
        (∀ j, Real.exp (α * y j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j))}
    (transInput x y (quantizedVRSTech α A)).toReal = -(1 / α) * Real.log (sInf S) := by
  intro S
  obtain ⟨hS_nn, hF_eq⟩ := farrellInput_deaVRSTech_eq_ofReal_lp hα hmem
  rw [transInput_quantizedVRSTech_eq_farrellInput hα hm hA hmem, hF_eq,
    ENNReal.toReal_ofReal hS_nn]

/-- Exponential form of the VRS input linear-programming characterization: the optimal LP
multiplier $\inf \lambda$ equals
$\mathbf{e}^{-\alpha \mathbb{D}_{\mathrm{in}}(x, y, T_{\mathbb{Q}_\alpha, V}(A))}$. -/
theorem lp_inf_quantizedVRSTech_eq_exp {l m n : ℕ} {α : ℝ} (hα : 0 < α) (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} (hA : ∀ k, (A k).1 ∈ nonnegOrthant m)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hmem : (x, y) ∈ quantizedVRSTech α A) :
    let S : Set ℝ :=
      {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, ∑ k, s k * Real.exp (α * (A k).1 i) ≤ lam * Real.exp (α * x i)) ∧
        (∀ j, Real.exp (α * y j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j))}
    sInf S = Real.exp (-α * (transInput x y (quantizedVRSTech α A)).toReal) := by
  intro S
  have hS_pos : 0 < sInf S := lp_inf_pos_quantizedVRSTech_general hα hm hmem
  rw [transInput_quantizedVRSTech_eq_lp hα hm hA hmem]
  have harg : -α * (-(1 / α) * Real.log (sInf S)) = Real.log (sInf S) := by
    field_simp [hα.ne']
  rw [harg, Real.exp_log hS_pos]

/-- Attainment of the infimum in the VRS input linear program (showing the infimum is a
minimum). -/
theorem lp_inf_mem_quantizedVRSTech {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmem : (x, y) ∈ quantizedVRSTech α A) :
    let S : Set ℝ :=
      {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, ∑ k, s k * Real.exp (α * (A k).1 i) ≤ lam * Real.exp (α * x i)) ∧
        (∀ j, Real.exp (α * y j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j))}
    sInf S ∈ S := by
  intro S
  obtain ⟨hS_nn, hF_eq⟩ := farrellInput_deaVRSTech_eq_ofReal_lp hα hmem
  have hmem_dea := sigmaMap_mem_deaVRSTech_of_mem hα hmem
  have hatt := (farrellInput_attained (sigmaMap α x) (sigmaMap α y)
    (instIsProductionTechDeaVRSTech (sigmaProdMap α ∘ A)).isClosed
    ⟨1, zero_le_one, by simpa only [one_mul] using hmem_dea⟩).2
  rw [hF_eq, ENNReal.toReal_ofReal hS_nn] at hatt
  exact (mem_lpSet_iff_deaVRSTech α A x y (sInf S)).mpr ⟨hS_nn, hatt⟩

end QuantizedModelsAndDEA

end Papers.arxiv_2408_08130
