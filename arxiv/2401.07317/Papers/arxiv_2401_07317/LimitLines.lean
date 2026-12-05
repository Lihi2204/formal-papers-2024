module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, "Remarks on some Limit
   Geometric Properties related to an Idempotent and Non-Associative Algebraic Structure",
   arXiv:2401.07317, https://arxiv.org/abs/2401.07317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07317.LimitOps
public import Papers.arxiv_2401_07317.FormsAndDeterminants
public import Papers.arxiv_2401_07317.IdempotentSpaces
public import PaperLib.Topology.Hyperspace.CompactLimits

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Algebraic Formulation of Limit Lines and Half-Lines

Formalizes Sections 4.1–4.2 (`\subsection{Algebraic Formulation of a Line}` and
`\subsection{Half-Lines and Inclusion Properties}`, lines 1792–2448) of
`main.tex` (`arXiv:2401.07317v1`) strictly inside
`namespace Papers.arxiv_2401_07317` under standard Lean axioms.

## Main declarations

* `euclidLine`, `phiLine`, `limitLine`: Euclidean lines $\mathcal{D}(x, y)$, $\varphi_p$-lines
  $\mathcal{D}^{(p)}(x, y)$, and algebraic limit lines $\mathcal{D}^\infty(x, y)$.
* `limitLine_subset_seqSetLiminf_phiLine`, `limcond`,
  `exists_subseq_params_of_mem_seqSetLimsup_phiLine`, `seqSetLimsup_phiLine_subset_limitLine`,
  `seqSetLiminf_phiLine_eq_limitLine`, `seqSetLimsup_phiLine_eq_limitLine`: Kuratowski–Painlevé
  limit $\Lim_{p\to\infty} \mathcal{D}^{(p)}(x, y) = \mathcal{D}^\infty(x, y)$ for $x \neq y$.
* `expl_construct_unbounded`, `not_zero_point_mem_limitLine_expl`: unboundedness example ($n = 3$)
  and counterexample showing $(0, 0, 1) \notin \mathcal{D}^\infty((3, -2, 1), (1, -1, 1))$.
* `isPathConnected_limitLine`: path-connectedness of $\mathcal{D}^\infty(x, y)$ via finite
  hyperplane-crossing subdivision of $\mathcal{D}^{(p)}(x, y)$ and same-orthant max/min paths.
* `boxSegment_subset_limitLine`, `not_isIdempotentSymmConvex_limitLine_example`,
  `limitLine_subset_of_isIdempotentSymmSubspace`: segment inclusion, non-convexity example, and
  repaired subspace inclusion (requiring $x, y \in Y$).
* `maslovBoxplus4`, `vecMaslovOtimes`, `vecMaslovBoxplus4`, `maslovLimitLine`,
  `psiLog_image_limitLine`, `isPathConnected_maslovLimitLine`: Maslov limit line
  $\widetilde{\mathcal{D}}^\infty(z, u)$ on $\widetilde{\mathbb{M}}^n$.
* `diffSupport`, `agreeSupport`, `projCoords`, `upperHalfLine`, `lowerHalfLine`,
  `upperHalfLine_subset_limitLine`, `lowerHalfLine_subset_limitLine`, `prop_linex`,
  `expl_halfLine_3d`: half-line components $\mathcal{D}_\pm(x, y)$ and inclusion properties.

## Formalization Notes

- Example `construct` (`lines 1991–2005`) and Example (`lines 2431–2445`): `z_δ = (3δ, -2δ, 1)`
  holds iff `1 < |δ| ∨ δ = 1`, and `(3δ, -2δ, 1) ∈ 𝒟^∞(x, y)` requires `|δ| ≥ 1` (`t ≥ 1`).
- Proposition (`line 2258`): requires $x \in Y$ and $y \in Y$
  (`limitLine_subset_of_isIdempotentSymmSubspace`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_07317

/-! ### Private `boxplus4` and `phiAdd` limit helpers -/

section Helpers

private lemma realOddPow_nonneg_of (p : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ realOddPow p a :=
  (realOddPow_nonneg_iff p).mpr ha
private lemma tendsto_realOddRoot_const_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ realOddRoot p c) atTop (𝓝 1) := by
  have hexp : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (2 * (p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hrpow := (tendsto_const_nhds (x := c)).rpow hexp (Or.inl hc.ne')
  rw [Real.rpow_zero] at hrpow; exact hrpow.congr fun p ↦ (realOddRoot_of_nonneg hc.le).symm
private lemma tendsto_realOddRoot_one_of_bounded {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hbound : ∀ᶠ k in atTop, a ≤ u k ∧ u k ≤ b) :
    Tendsto (fun k ↦ realOddRoot (φ k) (u k)) atTop (𝓝 1) :=
  have hb : 0 < b := ha.trans_le (let ⟨_, hk⟩ := hbound.exists; hk.1.trans hk.2)
  tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_realOddRoot_const_one ha).comp hφ)
    ((tendsto_realOddRoot_const_one hb).comp hφ)
    (hbound.mono fun k ⟨hle, _⟩ ↦ (realOddRoot_le_realOddRoot_iff (φ k)).mpr hle)
    (hbound.mono fun k ⟨_, hle⟩ ↦ (realOddRoot_le_realOddRoot_iff (φ k)).mpr hle)
private lemma tendsto_odd_pow_zero_of_eventually_le {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {w : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hw : ∀ᶠ k in atTop, |w k| ≤ r) :
    Tendsto (fun k ↦ w k ^ (2 * φ k + 1)) atTop (𝓝 0) := by
  have h2φ : Tendsto (fun k ↦ 2 * φ k + 1) atTop atTop := tendsto_atTop_atTop.mpr fun m ↦
    (tendsto_atTop_atTop.mp hφ m).imp fun N hN k hk ↦ by have := hN k hk; omega
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := r) (by rwa [abs_of_nonneg hr0])).comp h2φ)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hw.mono fun k hk ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hk _)
private lemma phiAdd_le_root2_max (p : ℕ) (a b : ℝ) : phiAdd p a b ≤ realOddRoot p 2 * max a b := by
  rw [phiAdd_def, ← realOddRoot_realOddPow p (max a b), ← realOddRoot_mul,
    realOddRoot_le_realOddRoot_iff]
  linarith [(realOddPow_le_realOddPow_iff p).mpr (le_max_left a b),
    (realOddPow_le_realOddPow_iff p).mpr (le_max_right a b)]
private lemma abs_phiSub_le_root2_max (p : ℕ) (a b : ℝ) :
    |phiSub p a b| ≤ realOddRoot p 2 * max |a| |b| :=
  (abs_phiSub_le p a b).trans (phiAdd_le_root2_max p |a| |b|)
private lemma realOddRoot_two_le_two (p : ℕ) : realOddRoot p 2 ≤ 2 := by
  nth_rw 2 [← realOddRoot_realOddPow p 2]; rw [realOddRoot_le_realOddRoot_iff, realOddPow_def]
  exact le_self_pow₀ (by norm_num) (by omega)
private lemma eq_of_abs_eq_not_neg {a b : ℝ} (h1 : |a| = |b|) (h2 : ¬(a = -b ∧ a ≠ 0)) : a = b :=
  (abs_eq_abs.mp h1).elim id fun h ↦ by
    have ha0 : a = 0 := by_contra fun hn ↦ h2 ⟨h, hn⟩; linarith
private lemma tendsto_phiAdd_of_tendsto_not_neg {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hno : ¬ (a = -b ∧ a ≠ 0)) :
    Tendsto (fun k ↦ phiAdd (φ k) (u k) (v k)) atTop (𝓝 (boxplus a b)) := by
  have hdom {u' v' : ℕ → ℝ} {a' b' : ℝ} (hu' : Tendsto u' atTop (𝓝 a'))
      (hv' : Tendsto v' atTop (𝓝 b')) (hlt : |b'| < |a'|) :
      Tendsto (fun k ↦ phiAdd (φ k) (u' k) (v' k)) atTop (𝓝 a') := by
    have ha' : a' ≠ 0 := fun h0 ↦ (abs_nonneg b').not_gt (by simpa [h0] using hlt)
    let r := (|a'| + |b'|) / 2; let θ := (|b'| + r) / (2 * r)
    have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg b', abs_pos.mpr ha']
    have hθ : θ < 1 := by dsimp [θ, r]; rw [div_lt_one (by positivity)]; linarith
    have hev : ∀ᶠ k in atTop, r ≤ |u' k| ∧ |v' k| ≤ (|b'| + r) / 2 :=
      (hu'.abs.eventually (le_mem_nhds (by dsimp [r]; linarith))).and
        (hv'.abs.eventually (ge_mem_nhds (by dsimp [r]; linarith)))
    let q : ℕ → ℝ := fun k ↦ (v' k / u' k) ^ (2 * φ k + 1)
    have hdiv : Tendsto q atTop (𝓝 0) := tendsto_odd_pow_zero_of_eventually_le hφ (by positivity) hθ
      (hev.mono fun k ⟨huk, hvk⟩ ↦ (abs_div (v' k) (u' k)).trans_le <|
        (div_le_div₀ (by positivity) hvk hr huk).trans_eq (by dsimp [θ]; rw [div_div]))
    have harg : ∀ᶠ k in atTop, (1 : ℝ) / 2 ≤ 1 + q k ∧ 1 + q k ≤ 3 / 2 :=
      (hdiv.eventually (Metric.ball_mem_nhds 0 (half_pos one_pos))).mono fun k hk ↦ by
        rw [Real.dist_eq, sub_zero, abs_lt] at hk; constructor <;> linarith
    have hlim := hu'.mul (tendsto_realOddRoot_one_of_bounded hφ (half_pos one_pos) harg)
    rw [mul_one] at hlim; refine hlim.congr' (hev.mono fun k ⟨huk, _⟩ ↦ ?_)
    have huk_ne : u' k ≠ 0 := abs_pos.mp (hr.trans_le huk); dsimp only
    rw [phiAdd_def, show realOddPow (φ k) (u' k) + realOddPow (φ k) (v' k) =
        realOddPow (φ k) (u' k) * (1 + q k) by
      dsimp only [q]; rw [realOddPow_def, realOddPow_def, div_pow]; field_simp [huk_ne],
      realOddRoot_mul, realOddRoot_realOddPow]
  have hpos_eq {u' v' : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hu' : Tendsto u' atTop (𝓝 c))
      (hv' : Tendsto v' atTop (𝓝 c)) :
      Tendsto (fun k ↦ phiAdd (φ k) (u' k) (v' k)) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hu'
      (by simpa only [Function.comp_apply, sup_idem, one_mul] using
        ((tendsto_realOddRoot_const_one two_pos).comp hφ).mul (hu'.sup_nhds hv'))
      ((hv'.eventually (le_mem_nhds hc)).mono fun k hvk ↦ by
        rw [phiAdd_def]; nth_rw 1 [← realOddRoot_realOddPow (φ k) (u' k)]
        rw [realOddRoot_le_realOddRoot_iff]; linarith [realOddPow_nonneg_of (φ k) hvk])
      (Eventually.of_forall fun k ↦ phiAdd_le_root2_max (φ k) (u' k) (v' k))
  rcases lt_trichotomy |a| |b| with hlt | heq | hgt
  · rw [boxplus_of_abs_lt hlt]; exact (hdom hv hu hlt).congr fun k ↦ phiAdd_comm (φ k) (v k) (u k)
  · have hab := eq_of_abs_eq_not_neg heq hno; subst hab; rw [boxplus_self]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · simpa only [neg_neg, ← neg_phiAdd] using (hpos_eq (neg_pos.mpr ha) hu.neg hv.neg).neg
    · exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by simpa only [Function.comp_apply, abs_zero, sup_idem, mul_zero] using
          ((tendsto_realOddRoot_const_one two_pos).comp hφ).mul (hu.abs.sup_nhds hv.abs))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦
          (Real.norm_eq_abs _).symm ▸ (abs_phiAdd_le _ _ _).trans (phiAdd_le_root2_max _ _ _)))
    · exact hpos_eq ha hu hv
  · rw [boxplus_of_abs_gt hgt]; exact hdom hu hv hgt
private lemma mul_boxplus4 (α a b c d : ℝ) :
    α * boxplus4 a b c d = boxplus4 (α * a) (α * b) (α * c) (α * d) := by
  rw [boxplus4_def, mul_fsum, boxplus4_def]; exact fsum_congr fun i _ ↦ by fin_cases i <;> rfl
private lemma boxplus4_perm' {a b c d a' b' c' d' : ℝ} (σ : Equiv.Perm (Fin 4))
    (h : ![a', b', c', d'] = ![a, b, c, d] ∘ σ) : boxplus4 a' b' c' d' = boxplus4 a b c d := by
  rw [boxplus4_def, h, boxplus4_def]
  refine tendsto_nhds_unique (tendsto_phiFinsetSum_fsum Finset.univ (![a, b, c, d] ∘ σ)) ?_
  have hs (p : ℕ) :
      phiFinsetSum p Finset.univ (![a, b, c, d] ∘ σ) = phiFinsetSum p Finset.univ ![a, b, c, d] :=
    congrArg (realOddRoot p) (Finset.sum_equiv σ (by simp) fun _ _ ↦ rfl)
  simpa only [hs] using tendsto_phiFinsetSum_fsum Finset.univ ![a, b, c, d]

private lemma boxplus4_swap_01 (a b c d : ℝ) : boxplus4 a b c d = boxplus4 b a c d :=
  boxplus4_perm' (Equiv.swap 0 1) (funext fun i ↦ by fin_cases i <;> rfl)
private lemma boxplus4_swap_12 (a b c d : ℝ) : boxplus4 a b c d = boxplus4 a c b d :=
  boxplus4_perm' (Equiv.swap 1 2) (funext fun i ↦ by fin_cases i <;> rfl)
private lemma boxplus4_swap_13 (a b c d : ℝ) : boxplus4 a b c d = boxplus4 a d c b :=
  boxplus4_perm' (Equiv.swap 1 3) (funext fun i ↦ by fin_cases i <;> rfl)
private lemma boxplus4_swap_23 (a b c d : ℝ) : boxplus4 a b c d = boxplus4 a b d c :=
  boxplus4_perm' (Equiv.swap 2 3) (funext fun i ↦ by fin_cases i <;> rfl)
private lemma boxplus4_swap_pairs (a b c d : ℝ) : boxplus4 a b c d = boxplus4 c d a b :=
  boxplus4_perm' ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun j ↦ by fin_cases j <;> rfl,
    fun j ↦ by fin_cases j <;> rfl⟩ (funext fun i ↦ by fin_cases i <;> rfl)
private lemma boxplus4_rev (a b c d : ℝ) : boxplus4 a b c d = boxplus4 d c b a := by
  rw [boxplus4_swap_pairs, boxplus4_swap_01, boxplus4_swap_23]
private lemma boxplus4_cancel_pair (a b d : ℝ) : boxplus4 a (-a) b d = boxplus b d := by
  refine tendsto_nhds_unique (tendsto_phiAdd4_boxplus4 a (-a) b d) ?_
  have h (p : ℕ) : phiAdd p (phiAdd p (phiAdd p a (-a)) b) d = phiAdd p b d := by simp
  simpa only [h] using tendsto_phiAdd_boxplus b d
private lemma boxplus4_cancel_13 (a b d : ℝ) : boxplus4 a b (-a) d = boxplus b d := by
  rw [boxplus4_swap_12, boxplus4_cancel_pair]
private lemma boxplus4_cancel_all (a b : ℝ) : boxplus4 a (-a) b (-b) = 0 := by
  rw [boxplus4_cancel_pair, boxplus_neg_self]
private lemma boxplus4_zero_right (a b : ℝ) : boxplus4 a 0 b 0 = boxplus a b := by
  refine tendsto_nhds_unique (tendsto_phiAdd4_boxplus4 a 0 b 0) ?_
  simpa only [phiAdd_zero] using tendsto_phiAdd_boxplus a b
private lemma boxplus4_zero_left (a b : ℝ) : boxplus4 0 0 a b = boxplus a b := by
  rw [boxplus4_swap_pairs, boxplus4_swap_12, boxplus4_zero_right]
private lemma boxplus4_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    boxplus4 a b c d = max (max a b) (max c d) := by
  rw [boxplus4_def, fsum_of_nonneg Finset.univ_nonempty fun i _ ↦ by fin_cases i <;> assumption]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
      fin_cases i <;> simp [le_max_of_le_left, le_max_of_le_right])
    (max_le
      (max_le (Finset.le_sup' ![a, b, c, d] (Finset.mem_univ (0 : Fin 4)))
        (Finset.le_sup' ![a, b, c, d] (Finset.mem_univ (1 : Fin 4))))
      (max_le (Finset.le_sup' ![a, b, c, d] (Finset.mem_univ (2 : Fin 4)))
        (Finset.le_sup' ![a, b, c, d] (Finset.mem_univ (3 : Fin 4)))))
private lemma boxplus4_sum_eq_zero_of_eq_zero {a b c d : ℝ} (h : boxplus4 a b c d = 0) :
    a + b + c + d = 0 := by
  have hp := congrArg (realOddPow 0)
    (phiFinsetSum_eq_zero_of_fsum_eq_zero (by rw [← boxplus4_def]; exact h) 0)
  rw [realOddPow_phiFinsetSum, realOddPow_zero, Fin.sum_univ_four] at hp
  simpa [realOddPow_def, add_assoc] using hp
private lemma boxplus4_of_le_abs_left {a b c : ℝ} (hba : b = a ∨ |b| < |a|)
    (hac : a ≠ -c ∨ a = 0) : boxplus4 a b 0 c = boxplus a c := by
  refine tendsto_nhds_unique (tendsto_phiAdd4_boxplus4 a b 0 c) ?_
  have hab : boxplus a b = a := hba.elim (fun h ↦ h ▸ boxplus_self a) boxplus_of_abs_gt
  have h1 : Tendsto (fun p ↦ phiAdd p a b) atTop (𝓝 a) := by
    simpa only [hab] using tendsto_phiAdd_boxplus a b
  have hno : ¬ (a = -c ∧ a ≠ 0) := fun ⟨h1, h2⟩ ↦ hac.elim (fun hne ↦ hne h1) h2
  simpa only [phiAdd_zero] using tendsto_phiAdd_of_tendsto_not_neg
    (φ := fun p ↦ p) tendsto_id h1 tendsto_const_nhds hno
private lemma boxplus4_double_right {a b : ℝ} (h : a ≠ -b ∨ a = 0) :
    boxplus4 a 0 b b = boxplus a b := by
  rw [boxplus4_swap_pairs, boxplus4_swap_23, boxplus4_of_le_abs_left (Or.inl rfl), boxplus_comm]
  exact h.elim (fun hne ↦ Or.inl fun h1 ↦ hne (by linarith)) fun h0 ↦
    (eq_or_ne b 0).elim Or.inr fun hb ↦ Or.inl fun h1 ↦ hb (by linarith)
private lemma boxplus4_double_left {a b : ℝ} (h : a ≠ -b ∨ a = 0) :
    boxplus4 a a 0 b = boxplus a b := by
  rw [boxplus4_swap_pairs, boxplus4_swap_01, boxplus4_double_right, boxplus_comm]
  exact h.elim (fun hne ↦ Or.inl fun h1 ↦ hne (by linarith)) fun h0 ↦
    (eq_or_ne b 0).elim Or.inr fun hb ↦ Or.inl fun h1 ↦ hb (by linarith)

private lemma boxplus4_of_abs_gt_others {a b c d : ℝ} (hb : |b| < |a|) (hc : |c| < |a|)
    (hd : |d| < |a|) : boxplus4 a b c d = a :=
  have ha0 : a ≠ 0 := fun h0 ↦ (abs_nonneg b).not_gt (by simpa [h0] using hb)
  eq_fsum_of_symmCount (symmCount_pos_of_witness (Finset.mem_univ (0 : Fin 4)) rfl fun j _ h ↦ by
    fin_cases j <;> dsimp at h <;>
      [exact ha0 (by linarith); exact hb.ne (by rw [h, abs_neg]);
       exact hc.ne (by rw [h, abs_neg]); exact hd.ne (by rw [h, abs_neg])])
    fun _ hx ↦ symmCount_eq_zero_of_abs_lt_all fun j _ ↦ by
      fin_cases j <;> [exact hx; exact hb.trans hx; exact hc.trans hx; exact hd.trans hx]

private lemma boxplus4_self_of_abs_lt {a b c : ℝ} (hb : |b| < |a|) (hc : |c| < |a|) :
    boxplus4 a b c a = a :=
  have ha0 : a ≠ 0 := fun h0 ↦ (abs_nonneg b).not_gt (by simpa [h0] using hb)
  eq_fsum_of_symmCount (symmCount_pos_of_witness (Finset.mem_univ (0 : Fin 4)) rfl fun j _ h ↦ by
    fin_cases j <;> dsimp at h <;>
      [exact ha0 (by linarith); exact hb.ne (by rw [h, abs_neg]);
       exact hc.ne (by rw [h, abs_neg]); exact ha0 (by linarith)])
    fun _ hx ↦ symmCount_eq_zero_of_abs_lt_all fun j _ ↦ by
      fin_cases j <;> [exact hx; exact hb.trans hx; exact hc.trans hx; exact hx]

private lemma boxplus4_le_one_eq_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (ha' : a ≠ -1) (hb' : b ≠ -1) : boxplus4 a b 0 1 = 1 :=
  eq_fsum_of_symmCount (symmCount_pos_of_witness (Finset.mem_univ (3 : Fin 4)) rfl fun j _ h ↦ by
    fin_cases j <;> dsimp at h <;> [exact ha' h; exact hb' h; norm_num at h; norm_num at h])
    fun _ hx ↦ symmCount_eq_zero_of_abs_lt_all fun j _ ↦ by
      rw [abs_one] at hx; fin_cases j <;> dsimp <;>
        [exact ha.trans_lt hx; exact hb.trans_lt hx;
         exact (by norm_num : |(0 : ℝ)| ≤ 1).trans_lt hx; exact abs_one.le.trans_lt hx]

private lemma boxplus4_double_one_of_le_one {a : ℝ} (ha : |a| ≤ 1) : boxplus4 a 0 1 1 = 1 := by
  by_cases ha' : a = -1
  · rw [ha', boxplus4_swap_13, boxplus4_swap_01, boxplus4_cancel_pair, boxplus_zero]
  · rw [boxplus4_double_right (Or.inl ha')]
    exact ha.lt_or_eq.elim (fun h ↦ boxplus_of_abs_lt (by simpa using h))
      fun h ↦ by rw [((abs_eq zero_le_one).mp h).resolve_right ha', boxplus_self]

end Helpers

/-! ### Euclidean lines, `φ_p`-lines, and algebraic limit lines (lines 1796–1807) -/

section LineDefs

/-- The Euclidean line `𝒟(x, y) = {t • x + s • y | t + s = 1}` passing through `x` and `y`. -/
def euclidLine {n : ℕ} (x y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ t s : ℝ, t + s = 1 ∧ z = t • x + s • y}
theorem euclidLine_def {n : ℕ} (x y : Fin n → ℝ) :
    euclidLine x y = {z | ∃ t s : ℝ, t + s = 1 ∧ z = t • x + s • y} := rfl
@[simp, grind =] theorem mem_euclidLine_iff {n : ℕ} {x y z : Fin n → ℝ} :
    z ∈ euclidLine x y ↔ ∃ t s : ℝ, t + s = 1 ∧ z = t • x + s • y := Iff.rfl
theorem euclidLine_comm {n : ℕ} (x y : Fin n → ℝ) : euclidLine x y = euclidLine y x := by
  ext z; exact ⟨fun ⟨t, s, h, hz⟩ ↦ ⟨s, t, add_comm t s ▸ h, hz.trans (add_comm _ _)⟩,
    fun ⟨t, s, h, hz⟩ ↦ ⟨s, t, add_comm t s ▸ h, hz.trans (add_comm _ _)⟩⟩
theorem left_mem_euclidLine {n : ℕ} (x y : Fin n → ℝ) : x ∈ euclidLine x y :=
  ⟨1, 0, add_zero 1, by simp⟩
theorem right_mem_euclidLine {n : ℕ} (x y : Fin n → ℝ) : y ∈ euclidLine x y :=
  ⟨0, 1, zero_add 1, by simp⟩

/-- Identification of `euclidLine x y` with Mathlib's `line[ℝ, x, y]` (`affineSpan ℝ {x, y}`). -/
theorem euclidLine_eq_affineSpan_pair {n : ℕ} (x y : Fin n → ℝ) :
    euclidLine x y = (affineSpan ℝ ({x, y} : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  ext z; rw [mem_euclidLine_iff, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  exact ⟨fun ⟨t, s, hts, hz⟩ ↦ ⟨s, by rw [AffineMap.lineMap_apply_module, hz, show t = 1 - s by
      linarith]⟩,
    fun ⟨r, hr⟩ ↦ ⟨1 - r, r, sub_add_cancel 1 r, by rw [← hr, AffineMap.lineMap_apply_module]⟩⟩

/-- Every Euclidean line `euclidLine x y` is convex in `Fin n → ℝ`. -/
theorem convex_euclidLine {n : ℕ} (x y : Fin n → ℝ) : Convex ℝ (euclidLine x y) := by
  rw [euclidLine_eq_affineSpan_pair]; exact (affineSpan ℝ ({x, y} : Set (Fin n → ℝ))).convex

/-- The `φ_p`-line `𝒟^(p)(x, y) = {t • x ⊕_p s • y | t ⊕_p s = 1}` in `Fin n → ℝ`. -/
noncomputable def phiLine (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ t s : ℝ, phiAdd p t s = 1 ∧ z = vecPhiAdd p (t • x) (s • y)}
theorem phiLine_def (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiLine p x y = {z | ∃ t s : ℝ, phiAdd p t s = 1 ∧ z = vecPhiAdd p (t • x) (s • y)} := rfl
@[simp, grind =] theorem mem_phiLine_iff (p : ℕ) {n : ℕ} {x y z : Fin n → ℝ} :
    z ∈ phiLine p x y ↔ ∃ t s : ℝ, phiAdd p t s = 1 ∧ z = vecPhiAdd p (t • x) (s • y) := Iff.rfl
theorem phiLine_comm (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : phiLine p x y = phiLine p y x := by
  ext z; exact ⟨fun ⟨t, s, h, hz⟩ ↦ ⟨s, t, phiAdd_comm p t s ▸ h, hz.trans (vecPhiAdd_comm p _ _)⟩,
    fun ⟨t, s, h, hz⟩ ↦ ⟨s, t, phiAdd_comm p t s ▸ h, hz.trans (vecPhiAdd_comm p _ _)⟩⟩
theorem left_mem_phiLine (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : x ∈ phiLine p x y :=
  ⟨1, 0, phiAdd_zero p 1, by simp⟩
theorem right_mem_phiLine (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : y ∈ phiLine p x y :=
  ⟨0, 1, zero_phiAdd p 1, by simp⟩

/-- Homeomorphic identification `𝒟^(p)(x, y) = φ_p⁻¹(𝒟(φ_p(x), φ_p(y)))`. -/
theorem phiLine_eq_image_euclidLine (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiLine p x y = (vecPhi p n).symm '' euclidLine (vecPhi p n x) (vecPhi p n y) := by
  ext z; rw [mem_phiLine_iff, Set.mem_image]
  refine ⟨fun ⟨t, s, hts, hz⟩ ↦ ⟨vecPhi p n z, ⟨realOddPow p t, realOddPow p s,
      by rw [← realOddPow_phiAdd p, hts, realOddPow_one],
      by rw [hz, vecPhi_add, vecPhi_smul_eq, vecPhi_smul_eq]⟩, (vecPhi p n).symm_apply_apply z⟩,
    fun ⟨w, ⟨a, b, hab, hw⟩, hwz⟩ ↦ ⟨realOddRoot p a, realOddRoot p b,
      by rw [phiAdd_def, realOddPow_realOddRoot, realOddPow_realOddRoot, hab, realOddRoot_one],
      by rw [← hwz, hw, vecPhiAdd_eq_symm, vecPhi_smul_eq, vecPhi_smul_eq,
        realOddPow_realOddRoot, realOddPow_realOddRoot]⟩⟩
theorem mem_phiLine_iff_vecPhi (p : ℕ) {n : ℕ} {x y z : Fin n → ℝ} :
    z ∈ phiLine p x y ↔ vecPhi p n z ∈ euclidLine (vecPhi p n x) (vecPhi p n y) := by
  rw [phiLine_eq_image_euclidLine]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ((vecPhi p n).apply_symm_apply w).symm ▸ hw,
    fun hz ↦ ⟨vecPhi p n z, hz, (vecPhi p n).symm_apply_apply z⟩⟩

/-- Parametric difference representation `z ∈ 𝒟^(p)(x, y) ↔ ∃ s, z = x ⊕_p s • (y ⊖_p x)`. -/
theorem phiLine_mem_iff_sub (p : ℕ) {n : ℕ} {x y z : Fin n → ℝ} :
    z ∈ phiLine p x y ↔ ∃ s : ℝ, z = vecPhiAdd p x (s • vecPhiSub p y x) := by
  rw [mem_phiLine_iff]
  refine ⟨fun ⟨t, s, hts, hz⟩ ↦ ⟨s, (vecPhi p n).injective ?_⟩,
    fun ⟨s, hz⟩ ↦ ⟨phiSub p 1 s, s, ?_, (vecPhi p n).injective ?_⟩⟩
  · have h1 : realOddPow p t = 1 - realOddPow p s := by
      have h := congrArg (realOddPow p) hts; rw [realOddPow_phiAdd, realOddPow_one] at h; linarith
    rw [hz, vecPhi_add, vecPhi_add, vecPhi_smul_eq, vecPhi_smul_eq, vecPhi_smul_eq, vecPhi_sub,
      h1, sub_smul, one_smul, smul_sub]; abel
  · rw [phiAdd_def, phiSub_eq, realOddPow_realOddRoot, realOddPow_one, sub_add_cancel,
      realOddRoot_one]
  · rw [hz, vecPhi_add, vecPhi_add, vecPhi_smul_eq, vecPhi_smul_eq, vecPhi_smul_eq, vecPhi_sub,
      phiSub_eq, realOddPow_realOddRoot, realOddPow_one, sub_smul, one_smul, smul_sub]; abel

/-- Every `φ_p`-segment between two points of `𝒟^(p)(x, y)` lies inside `𝒟^(p)(x, y)`. -/
theorem phiConvexHull_pair_subset_phiLine (p : ℕ) {n : ℕ} {x y u v : Fin n → ℝ}
    (hu : u ∈ phiLine p x y) (hv : v ∈ phiLine p x y) :
    phiConvexHull p {u, v} ⊆ phiLine p x y := by
  rw [phiConvexHull_pair_eq_segment, phiLine_eq_image_euclidLine]
  exact Set.image_mono ((convex_euclidLine _ _).segment_subset
    ((mem_phiLine_iff_vecPhi p).mp hu) ((mem_phiLine_iff_vecPhi p).mp hv))

/-- The algebraic limit line `𝒟^∞(x, y) = {t • x ⊞ r • x ⊞ s • y ⊞ w • y | t ⊞ r ⊞ s ⊞ w = 1}`
in `Fin n → ℝ`. -/
noncomputable def limitLine {n : ℕ} (x y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ t r s w : ℝ, boxplus4 t r s w = 1 ∧ z = vecBoxplus4 (t • x) (r • x) (s • y) (w • y)}
theorem limitLine_def {n : ℕ} (x y : Fin n → ℝ) : limitLine x y =
    {z | ∃ t r s w : ℝ, boxplus4 t r s w = 1 ∧ z = vecBoxplus4 (t • x) (r • x) (s • y) (w • y)} :=
  rfl
@[simp, grind =] theorem mem_limitLine_iff {n : ℕ} {x y z : Fin n → ℝ} : z ∈ limitLine x y ↔
    ∃ t r s w : ℝ, boxplus4 t r s w = 1 ∧ z = vecBoxplus4 (t • x) (r • x) (s • y) (w • y) :=
  Iff.rfl
theorem limitLine_comm {n : ℕ} (x y : Fin n → ℝ) : limitLine x y = limitLine y x := by
  suffices h : ∀ u v : Fin n → ℝ, limitLine u v ⊆ limitLine v u from subset_antisymm (h x y) (h y x)
  intro u v z ⟨t, r, s, w, hsum, hz⟩
  exact ⟨s, w, t, r, by rw [boxplus4_swap_pairs] at hsum; exact hsum,
    funext fun i ↦ by rw [hz]; simp only [vecBoxplus4_apply, boxplus4_swap_pairs]⟩
theorem left_mem_limitLine {n : ℕ} (x y : Fin n → ℝ) : x ∈ limitLine x y :=
  ⟨1, 0, 0, 0, by rw [boxplus4_zero_right, boxplus_zero],
    funext fun i ↦ by simp [boxplus4_zero_right]⟩
theorem right_mem_limitLine {n : ℕ} (x y : Fin n → ℝ) : y ∈ limitLine x y :=
  limitLine_comm x y ▸ left_mem_limitLine y x
@[simp] theorem limitLine_self {n : ℕ} (x : Fin n → ℝ) : limitLine x x = {x} := by
  ext z; simp only [mem_limitLine_iff, mem_singleton_iff]
  refine ⟨fun ⟨t, r, s, w, hsum, hz⟩ ↦ funext fun i ↦ ?_, fun hz ↦ hz ▸ left_mem_limitLine x x⟩
  rw [hz, vecBoxplus4_apply]; simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_comm t, mul_comm r, mul_comm s, mul_comm w, ← mul_boxplus4, hsum, mul_one]

end LineDefs

/-! ### Kuratowski–Painlevé limit `Lim_{p → ∞} 𝒟^(p)(x, y) = 𝒟^∞(x, y)` (lines 1809–1932) -/

section KuratowskiLimitLine

private lemma tendsto_realOddRoot_one_sub {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun q ↦ realOddRoot (φ q) (1 - u q)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun q ↦ 1 - u q) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hu
  refine tendsto_realOddRoot_one_of_bounded hφ (b := 3 / 2) (half_pos one_pos)
    ((h1.eventually (Metric.ball_mem_nhds 1 (half_pos one_pos))).mono fun q hq ↦ ?_)
  rw [Real.dist_eq, abs_lt] at hq; constructor <;> linarith

/-- Lemma `LiInclus` (line 1809): `𝒟^∞(x, y) ⊆ Li_{p → ∞} 𝒟^(p)(x, y)`. -/
theorem limitLine_subset_seqSetLiminf_phiLine {n : ℕ} (x y : Fin n → ℝ) :
    limitLine x y ⊆ TopologicalSpace.seqSetLiminf (fun p ↦ phiLine p x y) := by
  intro z ⟨α₁, α₂, β₁, β₂, hsum, hz⟩
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  let c : ℕ → ℝ := fun p ↦ phiAdd p (phiAdd p (phiAdd p α₁ α₂) β₁) β₂
  have hc_lim : Tendsto c atTop (𝓝 1) := hsum ▸ tendsto_phiAdd4_boxplus4 α₁ α₂ β₁ β₂
  have hc_ev : ∀ᶠ p in atTop, c p ≠ 0 :=
    (hc_lim.eventually (lt_mem_nhds one_pos)).mono fun _ h ↦ h.ne'
  refine ⟨fun p ↦ (1 / c p) • vecPhiAdd p (vecPhiAdd p (vecPhiAdd p (α₁ • x) (α₂ • x)) (β₁ • y))
      (β₂ • y), ?_, hc_ev.mono fun p hcp ↦ ?_⟩
  · simpa only [one_div, inv_one, one_smul, ← hz] using (hc_lim.inv₀ one_ne_zero).smul
      (tendsto_vecPhiAdd4_vecBoxplus4 (α₁ • x) (α₂ • x) (β₁ • y) (β₂ • y))
  have hc_pow : realOddPow p (c p) ≠ 0 := (realOddPow_eq_zero_iff p).not.mpr hcp
  have hpow_c : realOddPow p (c p) =
      realOddPow p α₁ + realOddPow p α₂ + realOddPow p β₁ + realOddPow p β₂ := by
    dsimp only [c]; simp only [realOddPow_phiAdd]
  refine (mem_phiLine_iff p).mpr
    ⟨realOddRoot p ((realOddPow p α₁ + realOddPow p α₂) / realOddPow p (c p)),
      realOddRoot p ((realOddPow p β₁ + realOddPow p β₂) / realOddPow p (c p)), ?_,
      (vecPhi p n).injective ?_⟩
  · rw [phiAdd_def, realOddPow_realOddRoot, realOddPow_realOddRoot, ← add_div,
      show realOddPow p α₁ + realOddPow p α₂ + (realOddPow p β₁ + realOddPow p β₂) =
        realOddPow p (c p) by linarith, div_self hc_pow, realOddRoot_one]
  · simp only [vecPhi_smul_eq, vecPhi_add, realOddPow_div, realOddPow_one, realOddPow_realOddRoot]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hc_pow]; ring

/-- Lemma `limcond` (line 1835): asymptotic constraints on subsequential limits of `s ⊕_p t = 1`. -/
theorem limcond {sSeq tSeq : ℕ → ℝ} {φ : ℕ → ℕ} {s t : ℝ} (hφ : StrictMono φ)
    (hsum : ∀ q, phiAdd (φ q) (sSeq (φ q)) (tSeq (φ q)) = 1)
    (hlim : Tendsto (fun q ↦ (sSeq (φ q), tSeq (φ q))) atTop (𝓝 (s, t))) :
    (1 < max |s| |t| → s = -t) ∧ (s = -t → |s| = |t| ∧ 1 ≤ |s|) ∧
    (min |s| |t| ≤ 1 → max s t = 1) ∧ (s ≠ -t → max s t = 1) := by
  have hs_lim : Tendsto (fun q ↦ sSeq (φ q)) atTop (𝓝 s) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have ht_lim : Tendsto (fun q ↦ tSeq (φ q)) atTop (𝓝 t) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hlt1 {aSeq bSeq : ℕ → ℝ} {a b : ℝ} (ha_lim : Tendsto aSeq atTop (𝓝 a))
      (hb_lim : Tendsto bSeq atTop (𝓝 b)) (hba : ∀ q, phiAdd (φ q) (aSeq q) (bSeq q) = 1)
      (ha : |a| < 1) : b = 1 := by
    let r := (|a| + 1) / 2
    have hpow0 := tendsto_odd_pow_zero_of_eventually_le hφ.tendsto_atTop (r := r)
      (by dsimp [r]; positivity) (by dsimp [r]; linarith)
      (ha_lim.abs.eventually (ge_mem_nhds (by dsimp [r]; linarith)))
    refine tendsto_nhds_unique hb_lim
      ((tendsto_realOddRoot_one_sub hφ.tendsto_atTop hpow0).congr fun q ↦ ?_)
    have hpow := congrArg (realOddPow (φ q)) (hba q)
    rw [realOddPow_phiAdd, realOddPow_one] at hpow
    rw [← realOddRoot_realOddPow (φ q) (bSeq q), show realOddPow (φ q) (bSeq q) =
      1 - (aSeq q) ^ (2 * φ q + 1) by rw [← realOddPow_def]; linarith]
  have hgt1 {aSeq bSeq : ℕ → ℝ} {a b : ℝ} (ha_lim : Tendsto aSeq atTop (𝓝 a))
      (hb_lim : Tendsto bSeq atTop (𝓝 b)) (hba : ∀ q, phiAdd (φ q) (aSeq q) (bSeq q) = 1)
      (ha : 1 < |a|) : a = -b := by
    let r := (1 + |a|) / 2; have hr_pos : 1 < r := by dsimp [r]; linarith
    have hev : ∀ᶠ q in atTop, r ≤ |aSeq q| :=
      ha_lim.abs.eventually (le_mem_nhds (by dsimp [r]; linarith))
    have hpow0 := tendsto_odd_pow_zero_of_eventually_le hφ.tendsto_atTop (w := fun q ↦ (aSeq q)⁻¹)
      (r := r⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hr_pos)
      (hev.mono fun q hq ↦ by rw [abs_inv]; exact inv_anti₀ (by positivity) hq)
    have hblim' := (ha_lim.neg).mul (tendsto_realOddRoot_one_sub hφ.tendsto_atTop hpow0)
    rw [mul_one] at hblim'
    have hbeq : b = -a := tendsto_nhds_unique hb_lim (hblim'.congr' (hev.mono fun q hq ↦ ?_))
    · linarith
    · have haq_ne : aSeq q ≠ 0 := abs_pos.mp ((zero_lt_one.trans hr_pos).trans_le hq)
      have hpow := congrArg (realOddPow (φ q)) (hba q)
      rw [realOddPow_phiAdd, realOddPow_one] at hpow
      have hfac : 1 - realOddPow (φ q) (aSeq q) =
          realOddPow (φ q) (-aSeq q) * (1 - (aSeq q)⁻¹ ^ (2 * φ q + 1)) := by
        rw [realOddPow_neg, realOddPow_def, inv_pow]; field_simp [haq_ne]; ring
      rw [← realOddRoot_realOddPow (φ q) (bSeq q), show realOddPow (φ q) (bSeq q) =
        1 - realOddPow (φ q) (aSeq q) by linarith, hfac, realOddRoot_mul, realOddRoot_realOddPow]
  have ha : 1 < max |s| |t| → s = -t := fun hmax ↦ (lt_max_iff.mp hmax).elim
    (hgt1 hs_lim ht_lim fun q ↦ hsum q)
    fun ht ↦ by linarith [hgt1 ht_lim hs_lim (fun q ↦ phiAdd_comm _ _ _ ▸ hsum q) ht]
  have hb : s = -t → |s| = |t| ∧ 1 ≤ |s| := fun hst ↦ ⟨by rw [hst, abs_neg], by_contra fun hlt ↦ by
    push Not at hlt; have ht1 := hlt1 hs_lim ht_lim (fun q ↦ hsum q) hlt
    rw [hst, abs_neg, ht1] at hlt; norm_num at hlt⟩
  have hc_aux {aSeq bSeq : ℕ → ℝ} {a b : ℝ} (ha_lim : Tendsto aSeq atTop (𝓝 a))
      (hb_lim : Tendsto bSeq atTop (𝓝 b)) (hba : ∀ q, phiAdd (φ q) (aSeq q) (bSeq q) = 1)
      (hle : |a| ≤ 1) : max a b = 1 := by
    rcases hle.lt_or_eq with hlt | heq
    · rw [hlt1 ha_lim hb_lim hba hlt]; exact max_eq_right (by linarith [(abs_lt.mp hlt).2])
    · have hb_le : b ≤ 1 := by_contra fun hgt ↦ by
        push Not at hgt
        have hba' := hgt1 hb_lim ha_lim (fun q ↦ phiAdd_comm _ _ _ ▸ hba q)
          (lt_of_lt_of_le (by linarith) (le_abs_self b))
        rcases (abs_eq zero_le_one).mp heq with rfl | rfl <;> linarith
      rcases (abs_eq zero_le_one).mp heq with rfl | rfl
      · exact max_eq_left hb_le
      · have hb_ge : 1 ≤ b := le_of_tendsto_of_tendsto tendsto_const_nhds hb_lim
          ((ha_lim.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun q hq ↦ by
            have hpow := congrArg (realOddPow (φ q)) (hba q)
            rw [realOddPow_phiAdd, realOddPow_one] at hpow
            have hap := (realOddPow_neg_iff (φ q)).mpr hq
            exact (realOddPow_le_realOddPow_iff (φ q)).mp (by rw [realOddPow_one]; linarith))
        rw [le_antisymm hb_le hb_ge]; norm_num
  have hc : min |s| |t| ≤ 1 → max s t = 1 := fun hmin ↦ (min_le_iff.mp hmin).elim
    (hc_aux hs_lim ht_lim fun q ↦ hsum q)
    fun ht ↦ by rw [max_comm]; exact hc_aux ht_lim hs_lim (fun q ↦ phiAdd_comm _ _ _ ▸ hsum q) ht
  exact ⟨ha, hb, hc, fun hne ↦
    hc ((min_le_max (a := |s|) (b := |t|)).trans (by_contra fun hgt ↦ hne (ha (not_le.mp hgt))))⟩

/-- Preliminary lemma (line 1848): every `z ∈ Ls_{p → ∞} 𝒟^(p)(x, y)` (`x ≠ y`) is approached
by a convergent parameter subsequence `((s^(p_q), t^(p_q))) → (s, t)` with
`z_i = s x_i ⊞ t y_i` whenever `s x_i ≠ -t y_i`. -/
theorem exists_subseq_params_of_mem_seqSetLimsup_phiLine {n : ℕ} {x y z : Fin n → ℝ}
    (hxy : x ≠ y) (hz : z ∈ TopologicalSpace.seqSetLimsup (fun p ↦ phiLine p x y)) :
    ∃ (sSeq tSeq : ℕ → ℝ) (φ : ℕ → ℕ) (s t : ℝ), StrictMono φ ∧
      (∀ q, phiAdd (φ q) (sSeq (φ q)) (tSeq (φ q)) = 1) ∧
      Tendsto (fun q ↦ (sSeq (φ q), tSeq (φ q))) atTop (𝓝 (s, t)) ∧
      Tendsto (fun q ↦ vecPhiAdd (φ q) (sSeq (φ q) • x) (tSeq (φ q) • y)) atTop (𝓝 z) ∧
      (∀ i : Fin n, s * x i ≠ -(t * y i) → z i = boxplus (s * x i) (t * y i)) := by
  classical
  obtain ⟨φ₀, u, hφ₀, hu_lim, hu_mem⟩ :=
    TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hz
  choose t₀ s₀ hts₀ hu_eq using fun k ↦ (mem_phiLine_iff (φ₀ k)).mp (hu_mem k)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := Function.ne_iff.mp hxy
  have hdiff_ne : boxminus (y i₀) (x i₀) ≠ 0 := boxminus_eq_zero_iff.not.mpr hi₀.symm
  have hev_diff : ∀ᶠ k in atTop,
      |boxminus (y i₀) (x i₀)| / 2 ≤ |phiSub (φ₀ k) (y i₀) (x i₀)| :=
    ((tendsto_phiSub_boxminus (y i₀) (x i₀)).comp hφ₀.tendsto_atTop).abs.eventually
      (le_mem_nhds (half_lt_self (abs_pos.mpr hdiff_ne)))
  have hev_u : ∀ᶠ k in atTop, |u k i₀| ≤ |z i₀| + 1 :=
    ((continuous_apply i₀).continuousAt.tendsto.comp hu_lim).abs.eventually
      (ge_mem_nhds (lt_add_one _))
  have hs_rel (k : ℕ) :
      s₀ k * phiSub (φ₀ k) (y i₀) (x i₀) = phiSub (φ₀ k) (u k i₀) (x i₀) := by
    apply realOddPow_injective (φ₀ k)
    have hpow := congrArg (realOddPow (φ₀ k)) (hts₀ k)
    rw [realOddPow_phiAdd, realOddPow_one] at hpow
    have hti : realOddPow (φ₀ k) (t₀ k) = 1 - realOddPow (φ₀ k) (s₀ k) := by linarith
    have hu_i : u k i₀ = phiAdd (φ₀ k) (t₀ k * x i₀) (s₀ k * y i₀) := by
      simpa [vecPhiAdd_apply] using congrFun (hu_eq k) i₀
    rw [realOddPow_mul, phiSub_eq, phiSub_eq, realOddPow_realOddRoot, realOddPow_realOddRoot,
      hu_i, realOddPow_phiAdd, realOddPow_mul, realOddPow_mul, hti]; ring
  let M : ℝ := 2 * (2 * max (|z i₀| + 1) |x i₀|) / |boxminus (y i₀) (x i₀)|
  have hs_bound : ∀ᶠ k in atTop, |s₀ k| ≤ M := (hev_diff.and hev_u).mono fun k ⟨hd, hu_k⟩ ↦ by
    have hd_pos : 0 < |phiSub (φ₀ k) (y i₀) (x i₀)| :=
      lt_of_lt_of_le (half_pos (abs_pos.mpr hdiff_ne)) hd
    have hnum : |phiSub (φ₀ k) (u k i₀) (x i₀)| ≤ 2 * max (|z i₀| + 1) |x i₀| :=
      (abs_phiSub_le_root2_max (φ₀ k) (u k i₀) (x i₀)).trans <|
        mul_le_mul (realOddRoot_two_le_two (φ₀ k)) (max_le_max hu_k le_rfl)
          (by positivity) (by norm_num)
    have hmul : |s₀ k| * |phiSub (φ₀ k) (y i₀) (x i₀)| = |phiSub (φ₀ k) (u k i₀) (x i₀)| := by
      rw [← abs_mul, hs_rel k]
    rw [eq_div_of_mul_eq hd_pos.ne' hmul]
    exact (div_le_div₀ (by positivity) hnum (half_pos (abs_pos.mpr hdiff_ne)) hd).trans_eq
      (by dsimp [M]; ring)
  have ht_bound : ∀ᶠ k in atTop, |t₀ k| ≤ 2 * max 1 M := hs_bound.mono fun k hk ↦ by
    have hte : t₀ k = phiSub (φ₀ k) 1 (s₀ k) := realOddPow_injective (φ₀ k) <| by
      have hpow := congrArg (realOddPow (φ₀ k)) (hts₀ k)
      rw [realOddPow_phiAdd, realOddPow_one] at hpow
      rw [phiSub_eq, realOddPow_realOddRoot, realOddPow_one]; linarith
    rw [hte]
    exact (abs_phiSub_le_root2_max (φ₀ k) 1 (s₀ k)).trans <|
      mul_le_mul (realOddRoot_two_le_two (φ₀ k)) (max_le_max (by norm_num) hk)
        (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_bound.and ht_bound)
  obtain ⟨⟨t, s⟩, _, ψ, hψ_mono, hpair_lim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (s := Set.Icc (-(2 * max 1 M)) (2 * max 1 M) ×ˢ Set.Icc (-M) M)
    (x := fun m ↦ (t₀ (m + N), s₀ (m + N))) fun m ↦
      ⟨abs_le.mp (hN (m + N) (Nat.le_add_left N m)).2,
        abs_le.mp (hN (m + N) (Nat.le_add_left N m)).1⟩
  let φ : ℕ → ℕ := fun q ↦ φ₀ (ψ q + N)
  have hφ_mono : StrictMono φ := fun a b hab ↦ hφ₀ (Nat.add_lt_add_right (hψ_mono hab) N)
  let pick (f : ℕ → ℝ) (m : ℕ) : ℝ := if h : ∃ q, φ q = m then f (ψ h.choose + N) else 0
  have hpick (f : ℕ → ℝ) (q : ℕ) : pick f (φ q) = f (ψ q + N) := by
    dsimp only [pick]; split_ifs with hex
    · rw [hφ_mono.injective hex.choose_spec]
    · exact absurd ⟨q, rfl⟩ hex
  have hs_lim : Tendsto (fun q ↦ pick t₀ (φ q)) atTop (𝓝 t) :=
    (continuous_fst.continuousAt.tendsto.comp hpair_lim).congr fun q ↦ (hpick t₀ q).symm
  have ht_lim : Tendsto (fun q ↦ pick s₀ (φ q)) atTop (𝓝 s) :=
    (continuous_snd.continuousAt.tendsto.comp hpair_lim).congr fun q ↦ (hpick s₀ q).symm
  have hz_lim : Tendsto (fun q ↦ vecPhiAdd (φ q) (pick t₀ (φ q) • x) (pick s₀ (φ q) • y))
      atTop (𝓝 z) :=
    (hu_lim.comp ((tendsto_add_atTop_nat N).comp hψ_mono.tendsto_atTop)).congr fun q ↦ by
      simp only [Function.comp_apply, hpick, φ, ← hu_eq]
  refine ⟨pick t₀, pick s₀, φ, t, s, hφ_mono, fun q ↦ by rw [hpick, hpick]; exact hts₀ (ψ q + N),
    hs_lim.prodMk_nhds ht_lim, hz_lim, fun i hi ↦ ?_⟩
  have hcoord : Tendsto (fun q ↦ phiAdd (φ q) (pick t₀ (φ q) * x i) (pick s₀ (φ q) * y i))
      atTop (𝓝 (z i)) :=
    ((continuous_apply i).continuousAt.tendsto.comp hz_lim).congr fun q ↦ by simp [vecPhiAdd_apply]
  exact tendsto_nhds_unique hcoord (tendsto_phiAdd_of_tendsto_not_neg hφ_mono.tendsto_atTop
    (hs_lim.mul_const (x i)) (ht_lim.mul_const (y i)) fun ⟨h, _⟩ ↦ hi h)

private lemma limitLine_of_opp_coeffs {n : ℕ} {x y z : Fin n → ℝ} {s t : ℝ}
    (hst : s = -t) (hs1 : 1 ≤ |s|) (hcoord : ∀ i : Fin n, (x i = y i ∧ z i = x i) ∨
      (x i ≠ y i ∧ z i = boxplus (s * x i) (t * y i))) : z ∈ limitLine x y := by
  rcases hs1.eq_or_lt with h_eq1 | hs_gt1
  · rcases (abs_eq zero_le_one).mp h_eq1.symm with rfl | rfl
    · refine ⟨1, 1, 0, -1, by rw [boxplus4_swap_13, boxplus4_cancel_pair, zero_boxplus],
        funext fun i ↦ ?_⟩
      rw [vecBoxplus4_apply]; simp only [Pi.smul_apply, smul_eq_mul, one_mul, zero_mul]
      rcases hcoord i with ⟨hxy, hzi⟩ | ⟨hxy, hzi⟩
      · rw [hzi, hxy, boxplus4_swap_13, neg_one_mul, boxplus4_cancel_pair, zero_boxplus]
      · rw [hzi, show t = -1 by linarith, one_mul, neg_one_mul,
          boxplus4_double_left (Or.inl fun h ↦ hxy (by linarith))]
    · refine ⟨-1, 0, 1, 1, by
        rw [boxplus4_swap_13, boxplus4_swap_01, boxplus4_cancel_pair, boxplus_zero],
        funext fun i ↦ ?_⟩
      rw [vecBoxplus4_apply]; simp only [Pi.smul_apply, smul_eq_mul, one_mul, zero_mul]
      rcases hcoord i with ⟨hxy, hzi⟩ | ⟨hxy, hzi⟩
      · rw [hzi, hxy, neg_one_mul, boxplus4_swap_13, boxplus4_swap_01, boxplus4_cancel_pair,
          boxplus_zero]
      · rw [hzi, show t = 1 by linarith, one_mul, neg_one_mul,
          boxplus4_double_right (Or.inl fun h ↦ hxy (by linarith))]
  · have ht_gt1 : 1 < |t| := by rwa [hst, abs_neg] at hs_gt1
    refine ⟨s, 1, 1 / 2, t, by rw [hst, boxplus4_swap_13, boxplus4_swap_01, boxplus4_cancel_pair,
        boxplus_of_abs_lt (by norm_num)], funext fun i ↦ ?_⟩
    rw [vecBoxplus4_apply]; simp only [Pi.smul_apply, smul_eq_mul, one_mul]
    rcases hcoord i with ⟨hxy, hzi⟩ | ⟨hxy, hzi⟩
    · rw [hzi, hxy, hst, boxplus4_swap_13, boxplus4_swap_01, neg_mul, boxplus4_cancel_pair]
      rcases eq_or_ne (y i) 0 with hy0 | hy0
      · simp [hy0]
      · exact (boxplus_of_abs_lt <| by
          have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
          rw [abs_mul, h12]; linarith [abs_pos.mpr hy0]).symm
    · rw [hzi]
      rcases eq_or_ne (x i) 0 with hxi0 | hxi_ne <;> rcases eq_or_ne (y i) 0 with hyi0 | hyi_ne
      · exact absurd (hxi0.trans hyi0.symm) hxy
      · rw [hxi0, mul_zero, zero_boxplus, boxplus4_zero_left]
        exact (boxplus_of_abs_lt <| by
          have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
          rw [abs_mul, abs_mul, h12]
          exact mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr hyi_ne)).symm
      · rw [hyi0, mul_zero, mul_zero, boxplus_zero, boxplus4_swap_12, boxplus4_zero_right]
        exact (boxplus_of_abs_gt <| by
          rw [abs_mul]
          exact lt_mul_of_one_lt_left (abs_pos.mpr hxi_ne) hs_gt1).symm
      · have hy_half (a : ℝ) (ha : |y i| ≤ |a|) : |(1 / 2 : ℝ) * y i| < |a| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact (by linarith [abs_pos.mpr hyi_ne] : (1 / 2 : ℝ) * |y i| < |y i|).trans_le ha
        have hx_lt : |x i| < |s * x i| :=
          (lt_mul_of_one_lt_left (abs_pos.mpr hxi_ne) hs_gt1).trans_eq (abs_mul s (x i)).symm
        rcases lt_trichotomy |x i| |y i| with hlt | heq | hgt
        · have hsx_lt : |s * x i| < |t * y i| := by
            rw [abs_mul, abs_mul, hst, abs_neg]; gcongr
          have hyt : |y i| < |t * y i| :=
            (lt_mul_of_one_lt_left (abs_pos.mpr hyi_ne) ht_gt1).trans_eq (abs_mul t (y i)).symm
          rw [boxplus_of_abs_lt hsx_lt, boxplus4_rev]
          exact (boxplus4_of_abs_gt_others (hy_half _ hyt.le) (hlt.trans hyt) hsx_lt).symm
        · have hxy_neg : y i = -x i :=
            (abs_eq_abs.mp heq).elim (fun h ↦ absurd h hxy) fun h ↦ by linarith
          have hty_eq : t * y i = s * x i := by rw [hxy_neg, hst]; ring
          rw [hty_eq, boxplus_self]
          exact (boxplus4_self_of_abs_lt hx_lt (hy_half _ (heq.symm.trans_lt hx_lt).le)).symm
        · have hty_lt : |t * y i| < |s * x i| := by
            rw [abs_mul, abs_mul, hst, abs_neg]; gcongr
          rw [boxplus_of_abs_gt hty_lt]
          exact (boxplus4_of_abs_gt_others hx_lt (hy_half _ (hgt.trans hx_lt).le) hty_lt).symm

private lemma limitLine_of_right_one {n : ℕ} {x y z : Fin n → ℝ} {s s' : ℝ}
    (hs1 : |s| ≤ 1) (hs_ne : s ≠ -1) (hs' : |s'| ≤ |s|)
    (hcoord : ∀ i : Fin n, (s * x i = -y i ∧ z i = s' * x i) ∨
      (s * x i ≠ -y i ∧ z i = boxplus (s * x i) (y i))) : z ∈ limitLine x y := by
  by_cases hneg : s' = -s
  · refine ⟨s, 0, 1, 1, boxplus4_double_one_of_le_one hs1, funext fun i ↦ ?_⟩
    rw [vecBoxplus4_apply]; simp only [Pi.smul_apply, smul_eq_mul, zero_mul, one_mul]
    rcases hcoord i with ⟨hyi, hzi⟩ | ⟨hne, hzi⟩
    · rw [hzi, hneg, neg_mul, hyi, neg_neg, boxplus4_swap_12, boxplus4_swap_01,
        boxplus4_cancel_pair, zero_boxplus]
    · rw [hzi, boxplus4_double_right (Or.inl hne)]
  · have hs'_ne : s' ≠ -1 := fun h1 ↦ hneg <| by
      rw [h1, ((abs_eq zero_le_one).mp (le_antisymm hs1 (by simpa [h1] using hs'))).resolve_right
        hs_ne]
    have hs'_ba : s' = s ∨ |s'| < |s| := hs'.lt_or_eq.elim Or.inr fun heq ↦
      Or.inl ((abs_eq_abs.mp heq).elim id fun h ↦ absurd h hneg)
    refine ⟨s, s', 0, 1, boxplus4_le_one_eq_one hs1 (hs'.trans hs1) hs_ne hs'_ne, funext fun i ↦ ?_⟩
    rw [vecBoxplus4_apply]; simp only [Pi.smul_apply, smul_eq_mul, zero_mul, one_mul]
    rcases hcoord i with ⟨hyi, hzi⟩ | ⟨hne, hzi⟩
    · rw [hzi, hyi, boxplus4_swap_13, boxplus4_swap_01, boxplus4_cancel_pair, zero_boxplus]
    · rw [hzi]; refine (boxplus4_of_le_abs_left ?_ (Or.inl hne)).symm
      rcases hs'_ba with rfl | hlt
      · exact Or.inl rfl
      · exact (eq_or_ne (x i) 0).elim (fun h ↦ Or.inl (by simp [h])) fun h ↦
          Or.inr (by rw [abs_mul, abs_mul]; exact mul_lt_mul_of_pos_right hlt (abs_pos.mpr h))

private lemma seqSetLimsup_phiLine_case_c {n : ℕ} {x y z : Fin n → ℝ}
    {sSeq tSeq : ℕ → ℝ} {φ : ℕ → ℕ} {s : ℝ} (hφ : StrictMono φ)
    (hs_lim : Tendsto (fun q ↦ sSeq (φ q)) atTop (𝓝 s))
    (ht_lim : Tendsto (fun q ↦ tSeq (φ q)) atTop (𝓝 1))
    (hz_lim : Tendsto (fun q ↦ vecPhiAdd (φ q) (sSeq (φ q) • x) (tSeq (φ q) • y)) atTop (𝓝 z))
    (hs1 : |s| ≤ 1) (hs_ne : s ≠ -1)
    (hz_eq : ∀ i : Fin n, s * x i ≠ -(1 * y i) → z i = boxplus (s * x i) (1 * y i))
    (hi0 : ∃ i₀ : Fin n, boxplus (s * x i₀) (1 * y i₀) = 0 ∧ x i₀ ≠ y i₀) :
    z ∈ limitLine x y := by
  obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hi0
  have hy_eq : ∀ i : Fin n, boxplus (s * x i) (y i) = 0 → y i = -(s * x i) := fun _ hi ↦
    boxplus_eq_zero_iff.mp hi
  have hx0_ne : x i₀ ≠ 0 := fun h0 ↦ hi₀_ne <| by
    have hy0 := hy_eq i₀ (by simpa using hi₀_mem); rw [h0, mul_zero, neg_zero] at hy0; linarith
  let u : ℕ → ℝ := fun q ↦ phiSub (φ q) (sSeq (φ q)) (s * tSeq (φ q))
  have hu_mul (i : Fin n) (hi : boxplus (s * x i) (y i) = 0) (q : ℕ) :
      phiAdd (φ q) (sSeq (φ q) * x i) (tSeq (φ q) * y i) = u q * x i :=
    realOddPow_injective (φ q) <| by
      dsimp only [u]; rw [realOddPow_phiAdd, realOddPow_mul, realOddPow_mul, realOddPow_mul,
        phiSub_eq, realOddPow_realOddRoot, hy_eq i hi, realOddPow_neg, realOddPow_mul,
        realOddPow_mul]; ring
  have hzi₀ : Tendsto (fun q ↦ u q * x i₀) atTop (𝓝 (z i₀)) :=
    ((continuous_apply i₀).continuousAt.tendsto.comp hz_lim).congr fun q ↦ by
      simp [vecPhiAdd_apply, hu_mul i₀ (by simpa using hi₀_mem) q]
  let s' : ℝ := z i₀ / x i₀
  have hu_lim : Tendsto u atTop (𝓝 s') := by
    simpa only [mul_div_cancel_right₀ _ hx0_ne] using hzi₀.div_const (x i₀)
  have hs'_bound : |s'| ≤ |s| := by
    have hlim_abs := ((tendsto_realOddRoot_const_one two_pos).comp hφ.tendsto_atTop).mul
      (hs_lim.abs.sup_nhds (ht_lim.const_mul s).abs)
    rw [one_mul, mul_one, max_self] at hlim_abs
    exact le_of_tendsto_of_tendsto hu_lim.abs hlim_abs
      (Eventually.of_forall fun q ↦ abs_phiSub_le_root2_max (φ q) (sSeq (φ q)) (s * tSeq (φ q)))
  refine limitLine_of_right_one hs1 hs_ne hs'_bound fun i ↦ ?_
  by_cases hi : boxplus (s * x i) (y i) = 0
  · refine Or.inl ⟨by linarith [boxplus_eq_zero_iff.mp hi], tendsto_nhds_unique
      (((continuous_apply i).continuousAt.tendsto.comp hz_lim).congr fun q ↦ by
        simp [vecPhiAdd_apply, hu_mul i hi q]) (hu_lim.mul_const (x i))⟩
  · have hne : s * x i ≠ -y i := fun h ↦ by simp [h] at hi
    exact Or.inr ⟨hne, by simpa using hz_eq i (by simpa using hne)⟩

private lemma seqSetLimsup_phiLine_of_t_one {n : ℕ} {x y z : Fin n → ℝ}
    {sSeq tSeq : ℕ → ℝ} {φ : ℕ → ℕ} {s : ℝ} (hφ : StrictMono φ)
    (hs_lim : Tendsto (fun q ↦ sSeq (φ q)) atTop (𝓝 s))
    (ht_lim : Tendsto (fun q ↦ tSeq (φ q)) atTop (𝓝 1))
    (hz_lim : Tendsto (fun q ↦ vecPhiAdd (φ q) (sSeq (φ q) • x) (tSeq (φ q) • y)) atTop (𝓝 z))
    (hs1 : |s| ≤ 1) (hs_ne : s ≠ -1)
    (hz_eq : ∀ i : Fin n, s * x i ≠ -(1 * y i) → z i = boxplus (s * x i) (1 * y i)) :
    z ∈ limitLine x y := by
  by_cases hi0 : ∃ i₀ : Fin n, boxplus (s * x i₀) (1 * y i₀) = 0 ∧ x i₀ ≠ y i₀
  · exact seqSetLimsup_phiLine_case_c hφ hs_lim ht_lim hz_lim hs1 hs_ne hz_eq hi0
  · push Not at hi0; refine limitLine_of_right_one hs1 hs_ne le_rfl fun i ↦ ?_
    by_cases hi : s * x i = -y i
    · have hxy_i : x i = y i := hi0 i (by rw [one_mul, hi, neg_boxplus_self])
      have hxi0 : x i = 0 := by_contra fun h0 ↦ hs_ne (mul_right_cancel₀ h0 (by linarith [hxy_i]))
      have hz_i' : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (z i)) :=
        ((continuous_apply i).continuousAt.tendsto.comp hz_lim).congr fun q ↦ by
          simp [vecPhiAdd_apply, ← hxy_i, hxi0]
      exact Or.inl ⟨hi, by rw [tendsto_nhds_unique hz_i' tendsto_const_nhds, hxi0, mul_zero]⟩
    · exact Or.inr ⟨hi, by simpa only [one_mul] using hz_eq i (by simpa only [one_mul] using hi)⟩

/-- Proposition `LiInclus` (line 1868): `Ls_{p → ∞} 𝒟^(p)(x, y) ⊆ 𝒟^∞(x, y)` for `x ≠ y`. -/
theorem seqSetLimsup_phiLine_subset_limitLine {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    TopologicalSpace.seqSetLimsup (fun p ↦ phiLine p x y) ⊆ limitLine x y := by
  intro z hz
  obtain ⟨sSeq, tSeq, φ, s, t, hφ, hsum, hpair_lim, hz_lim, hz_eq⟩ :=
    exists_subseq_params_of_mem_seqSetLimsup_phiLine hxy hz
  have hs_lim := continuous_fst.continuousAt.tendsto.comp hpair_lim
  have ht_lim := continuous_snd.continuousAt.tendsto.comp hpair_lim
  obtain ⟨hla, hlb, _, hld⟩ := limcond hφ hsum hpair_lim
  by_cases hst : s = -t
  · have hI_eq : ∀ i : Fin n, boxplus (s * x i) (t * y i) = 0 → x i = y i := fun i hi ↦ by
      have hs0 : s ≠ 0 := fun h0 ↦ by have := (hlb hst).2; norm_num [h0] at this
      have ht0 : t ≠ 0 := fun h0 ↦ hs0 (by rw [hst, h0, neg_zero])
      have h1 : t * y i = -(s * x i) := boxplus_eq_zero_iff.mp hi
      rw [hst] at h1; exact mul_left_cancel₀ ht0 (by linarith)
    refine limitLine_of_opp_coeffs hst (hlb hst).2 fun i ↦ ?_
    by_cases hi : boxplus (s * x i) (t * y i) = 0
    · have hconst (q : ℕ) : phiAdd (φ q) (sSeq (φ q) * x i) (tSeq (φ q) * y i) = x i :=
        realOddPow_injective (φ q) <| by
          have hpow := congrArg (realOddPow (φ q)) (hsum q)
          rw [realOddPow_phiAdd, realOddPow_one] at hpow
          rw [realOddPow_phiAdd, realOddPow_mul, realOddPow_mul, hI_eq i hi, ← add_mul, hpow,
            one_mul]
      exact Or.inl ⟨hI_eq i hi, tendsto_nhds_unique (((continuous_apply i).continuousAt.tendsto.comp
        hz_lim).congr fun q ↦ by simp [vecPhiAdd_apply, hconst q]) tendsto_const_nhds⟩
    · exact Or.inr ⟨fun h ↦ by simp [h, hst] at hi, hz_eq i fun h ↦ by simp [h] at hi⟩
  · have hle : max |s| |t| ≤ 1 := by_contra fun hgt ↦ hst (hla (not_le.mp hgt))
    rcases max_choice s t with hst_eq | hst_eq <;> rw [hld hst] at hst_eq
    · have hs1 : s = 1 := hst_eq.symm; subst hs1; rw [limitLine_comm]
      exact seqSetLimsup_phiLine_of_t_one hφ ht_lim hs_lim
        (hz_lim.congr fun q ↦ vecPhiAdd_comm _ _ _) (hle.trans' (le_max_right _ _))
        (fun h ↦ hst (by linarith)) fun i hi ↦ by
          rw [boxplus_comm]; exact hz_eq i fun h ↦ hi (by linarith)
    · have ht1 : t = 1 := hst_eq.symm; subst ht1
      exact seqSetLimsup_phiLine_of_t_one hφ hs_lim ht_lim hz_lim
        (hle.trans' (le_max_left _ _)) (fun h ↦ hst (by linarith)) hz_eq

/-- Proposition `LiInclus` (line 1868): `Li_{p → ∞} 𝒟^(p)(x, y) = 𝒟^∞(x, y)` for `x ≠ y`. -/
theorem seqSetLiminf_phiLine_eq_limitLine {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    TopologicalSpace.seqSetLiminf (fun p ↦ phiLine p x y) = limitLine x y :=
  subset_antisymm ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _).trans
    (seqSetLimsup_phiLine_subset_limitLine hxy)) (limitLine_subset_seqSetLiminf_phiLine x y)

/-- Proposition `LiInclus` (line 1868): `Ls_{p → ∞} 𝒟^(p)(x, y) = 𝒟^∞(x, y)` for `x ≠ y`. -/
theorem seqSetLimsup_phiLine_eq_limitLine {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    TopologicalSpace.seqSetLimsup (fun p ↦ phiLine p x y) = limitLine x y :=
  subset_antisymm (seqSetLimsup_phiLine_subset_limitLine hxy)
    ((limitLine_subset_seqSetLiminf_phiLine x y).trans
      (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _))

end KuratowskiLimitLine

/-! ### Unboundedness, path-connectedness, convexity, and Maslov lines (lines 1991–2270) -/

section GeometryAndSubspaces

/-- Counterexample showing `(0, 0, 1) ∉ 𝒟^∞((3, -2, 1), (1, -1, 1))`, so the parametrization in
Example `construct` (line 1991) and Example (line 2418) fails at `δ = 0` (`t = 0`). -/
theorem not_zero_point_mem_limitLine_expl :
    (![0, 0, 1] : Fin 3 → ℝ) ∉ limitLine (![3, -2, 1] : Fin 3 → ℝ) ![1, -1, 1] := by
  rintro ⟨t, r, s, w, hsum, hz⟩
  have hlin0 := boxplus4_sum_eq_zero_of_eq_zero (show boxplus4 (t * 3) (r * 3) s w = 0 by
    simpa [vecBoxplus4_apply] using (congrFun hz 0).symm)
  have hlin1 := boxplus4_sum_eq_zero_of_eq_zero
    (show boxplus4 (t * (-2)) (r * (-2)) (-s) (-w) = 0 by
      simpa [vecBoxplus4_apply] using (congrFun hz 1).symm)
  rw [(by linarith : r = -t), (by linarith : w = -s), boxplus4_cancel_all] at hsum
  norm_num at hsum

/-- Example `construct` (`lines 1991–2005`): for `x = (3, -2, 1)` and `y = (1, -1, 1)`,
`1 ⊞ δ ⊞ (-δ) ⊞ 0 = 1` and `z_δ := 1 x ⊞ δ x ⊞ (-δ) y ⊞ 0 y ∈ 𝒟^∞(x, y)` for every `δ ∈ ℝ`,
`z_δ = (3δ, -2δ, 1)` iff `1 < |δ| ∨ δ = 1`, `(3δ, -2δ, 1) ∈ 𝒟^∞(x, y)` for all `|δ| ≥ 1`, and
`lim_{|δ| → ∞} ‖z_δ‖ = +∞`, so `𝒟^∞(x, y)` is unbounded. -/
theorem expl_construct_unbounded :
    let x : Fin 3 → ℝ := ![3, -2, 1]
    let y : Fin 3 → ℝ := ![1, -1, 1]
    (∀ δ : ℝ, boxplus4 1 δ (-δ) 0 = 1 ∧
      vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((-δ) • y) ((0 : ℝ) • y) ∈ limitLine x y) ∧
    (∀ δ : ℝ, 1 ≤ |δ| → (![3 * δ, -2 * δ, 1] : Fin 3 → ℝ) ∈ limitLine x y) ∧
    (∀ δ : ℝ,
      vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((-δ) • y) ((0 : ℝ) • y) = ![3 * δ, -2 * δ, 1] ↔
        1 < |δ| ∨ δ = 1) ∧
    Tendsto (fun δ : ℝ ↦ ‖vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((-δ) • y) ((0 : ℝ) • y)‖)
      (Filter.comap abs atTop) atTop ∧
    Tendsto (fun δ : ℝ ↦ ‖(![3 * δ, -2 * δ, 1] : Fin 3 → ℝ)‖)
      (Filter.comap abs atTop) atTop ∧
    ¬ Bornology.IsBounded (limitLine x y) := by
  intro x y
  have hsum1 (δ : ℝ) : boxplus4 1 δ (-δ) 0 = 1 := by
    rw [boxplus4_swap_01, boxplus4_cancel_13, boxplus_zero]
  have hswap (δ : ℝ) : vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((-δ) • y) ((0 : ℝ) • y) =
      vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((0 : ℝ) • y) ((-δ) • y) :=
    funext fun i ↦ by simp only [vecBoxplus4_apply, boxplus4_swap_23]
  have hgt_eq : ∀ δ : ℝ, 1 < |δ| →
      vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((0 : ℝ) • y) ((-δ) • y) = ![3 * δ, -2 * δ, 1] := by
    intro δ hδ; ext i
    simp only [x, y, vecBoxplus4_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul]
    fin_cases i <;> dsimp
    · rw [boxplus4_swap_01, mul_comm δ 3, mul_one]
      exact boxplus4_of_abs_gt_others (by rw [abs_mul]; norm_num; linarith)
        (by rw [abs_zero, abs_mul]; exact mul_pos (by norm_num) (zero_lt_one.trans hδ))
        (by rw [abs_neg, abs_mul]; norm_num; linarith)
    · rw [boxplus4_swap_01, show δ * (-2) = -2 * δ by ring, show -δ * -1 = δ by ring]
      exact boxplus4_of_abs_gt_others (by rw [abs_mul]; norm_num; linarith)
        (by rw [abs_zero, abs_mul]; exact mul_pos (by norm_num) (zero_lt_one.trans hδ))
        (by rw [abs_mul]; norm_num; linarith)
    · rw [mul_one, mul_one, boxplus4_swap_23, boxplus4_swap_01, boxplus4_cancel_13, boxplus_zero]
  have hone_eq :
      vecBoxplus4 ((1 : ℝ) • x) ((1 : ℝ) • x) ((0 : ℝ) • y) ((-1 : ℝ) • y) =
        ![3 * 1, -2 * 1, 1] := funext fun i ↦ by
    rw [vecBoxplus4_apply]; fin_cases i
    · change boxplus4 ((1 : ℝ) * 3) ((1 : ℝ) * 3) ((0 : ℝ) * 1) ((-1 : ℝ) * 1) = 3 * 1
      rw [one_mul, zero_mul, neg_one_mul, mul_one,
        boxplus4_double_left (Or.inl (by norm_num)), boxplus_of_abs_gt (by norm_num)]
    · change boxplus4 ((1 : ℝ) * (-2)) ((1 : ℝ) * (-2)) ((0 : ℝ) * (-1)) ((-1 : ℝ) * (-1)) = -2 * 1
      rw [one_mul, zero_mul, show (-1 : ℝ) * (-1) = 1 by norm_num, mul_one,
        boxplus4_double_left (Or.inl (by norm_num)), boxplus_of_abs_gt (by norm_num)]
    · change boxplus4 ((1 : ℝ) * 1) ((1 : ℝ) * 1) ((0 : ℝ) * 1) ((-1 : ℝ) * 1) = 1
      rw [one_mul, zero_mul, neg_one_mul, boxplus4_swap_23, boxplus4_swap_01,
        boxplus4_cancel_13, boxplus_zero]
  have hiff : ∀ δ : ℝ,
      vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((-δ) • y) ((0 : ℝ) • y) = ![3 * δ, -2 * δ, 1] ↔
        1 < |δ| ∨ δ = 1 := fun δ ↦ by
    rw [hswap]
    refine ⟨fun heq ↦ ?_, fun h ↦ h.elim (hgt_eq δ) (fun h1 ↦ h1 ▸ hone_eq)⟩
    by_contra hnot; push Not at hnot
    obtain ⟨hle, hne1⟩ := hnot
    have hc0 := congrFun heq 0
    simp only [x, y, vecBoxplus4_apply, Pi.smul_apply, smul_eq_mul, one_mul,
      Matrix.cons_val_zero, mul_one] at hc0
    rcases hle.lt_or_eq with hlt | habs1
    · have h3 : boxplus4 3 (δ * 3) 0 (-δ) = 3 := boxplus4_of_abs_gt_others
        (by rw [abs_mul]; norm_num; linarith) (by norm_num) (by rw [abs_neg]; norm_num; linarith)
      rw [h3] at hc0; exact hne1 (by linarith)
    · have hdm1 : δ = -1 := (abs_eq zero_le_one).mp habs1 |>.resolve_left hne1
      subst hdm1
      rw [show (-1 : ℝ) * 3 = -3 by norm_num, neg_neg, boxplus4_cancel_pair, zero_boxplus] at hc0
      norm_num at hc0
  have hmem : ∀ δ : ℝ, 1 ≤ |δ| → (![3 * δ, -2 * δ, 1] : Fin 3 → ℝ) ∈ limitLine x y := by
    intro δ hδ; rcases hδ.eq_or_lt with heq | hgt
    · rcases (abs_eq zero_le_one).mp heq.symm with rfl | rfl
      · exact ⟨1, 1, -1, 0, hsum1 1, (hiff 1 |>.mpr (Or.inr rfl)).symm⟩
      · refine ⟨-1, 0, 1, 1, boxplus4_double_one_of_le_one (by norm_num : |(-1 : ℝ)| ≤ 1),
          funext fun i ↦ ?_⟩
        rw [vecBoxplus4_apply]; fin_cases i
        · change 3 * (-1 : ℝ) = boxplus4 ((-1 : ℝ) * 3) ((0 : ℝ) * 3) ((1 : ℝ) * 1) ((1 : ℝ) * 1)
          rw [show (3 : ℝ) * (-1) = -3 by norm_num, neg_one_mul, zero_mul, one_mul,
            boxplus4_double_right (Or.inl (by norm_num)), boxplus_of_abs_gt (by norm_num)]
        · change -2 * (-1 : ℝ) =
            boxplus4 ((-1 : ℝ) * (-2)) ((0 : ℝ) * (-2)) ((1 : ℝ) * (-1)) ((1 : ℝ) * (-1))
          rw [show (-2 : ℝ) * (-1) = 2 by norm_num, show (-1 : ℝ) * (-2) = 2 by norm_num,
            zero_mul, one_mul, boxplus4_double_right (Or.inl (by norm_num)),
            boxplus_of_abs_gt (by norm_num)]
        · change (1 : ℝ) = boxplus4 ((-1 : ℝ) * 1) ((0 : ℝ) * 1) ((1 : ℝ) * 1) ((1 : ℝ) * 1)
          rw [neg_one_mul, zero_mul, one_mul]
          exact (boxplus4_double_one_of_le_one (by norm_num : |(-1 : ℝ)| ≤ 1)).symm
    · exact ⟨1, δ, -δ, 0, hsum1 δ, (hiff δ |>.mpr (Or.inl hgt)).symm⟩
  have htend_ray : Tendsto (fun δ : ℝ ↦ ‖(![3 * δ, -2 * δ, 1] : Fin 3 → ℝ)‖)
      (Filter.comap abs atTop) atTop := by
    rw [tendsto_atTop]
    intro R
    refine Filter.mem_comap.mpr ⟨Set.Ici (max 0 R), Filter.Ici_mem_atTop _, fun δ hδ ↦ ?_⟩
    change R ≤ ‖(![3 * δ, -2 * δ, 1] : Fin 3 → ℝ)‖
    have h0 : 3 * |δ| ≤ ‖(![3 * δ, -2 * δ, 1] : Fin 3 → ℝ)‖ := by
      simpa [Real.norm_eq_abs, abs_mul] using
        norm_le_pi_norm (![3 * δ, -2 * δ, 1] : Fin 3 → ℝ) 0
    have hge : max 0 R ≤ |δ| := hδ
    linarith [le_max_left (0 : ℝ) R, le_max_right (0 : ℝ) R]
  have htend_z : Tendsto (fun δ : ℝ ↦
      ‖vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((-δ) • y) ((0 : ℝ) • y)‖)
      (Filter.comap abs atTop) atTop :=
    htend_ray.congr' (Filter.mem_comap.mpr ⟨Set.Ici 2, Filter.Ici_mem_atTop 2, fun δ hδ ↦ by
      change ‖(![3 * δ, -2 * δ, 1] : Fin 3 → ℝ)‖ =
        ‖vecBoxplus4 ((1 : ℝ) • x) (δ • x) ((-δ) • y) ((0 : ℝ) • y)‖
      have hgt : 1 < |δ| := lt_of_lt_of_le one_lt_two hδ
      rw [(hiff δ).mpr (Or.inl hgt)]⟩)
  refine ⟨fun δ ↦ ⟨hsum1 δ, ⟨1, δ, -δ, 0, hsum1 δ, rfl⟩⟩, hmem, hiff, htend_z, htend_ray,
    fun hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hlarge : 3 * max C 1 ≤ ‖(![3 * max C 1, -2 * max C 1, 1] : Fin 3 → ℝ)‖ := by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1))]
      using norm_le_pi_norm (![3 * max C 1, -2 * max C 1, 1] : Fin 3 → ℝ) 0
  have hleC := hC _ (hmem (max C 1) ((le_max_right C 1).trans (le_abs_self _)))
  linarith [le_max_left C (1 : ℝ), le_max_right C (1 : ℝ)]

private lemma joinedIn_limitLine_of_sameOrthant_approx {n : ℕ} {x y A B : Fin n → ℝ}
    (hxy : x ≠ y) {φ : ℕ → ℕ} (hφ : StrictMono φ) {A_seq B_seq : ℕ → Fin n → ℝ}
    (hA_mem : ∀ q, A_seq q ∈ phiLine (φ q) x y) (hB_mem : ∀ q, B_seq q ∈ phiLine (φ q) x y)
    (horth : ∀ q (i : Fin n), 0 ≤ A_seq q i * B_seq q i)
    (hA_lim : Tendsto A_seq atTop (𝓝 A)) (hB_lim : Tendsto B_seq atTop (𝓝 B)) :
    JoinedIn (limitLine x y) A B := by
  have horth_lim : ∀ i : Fin n, 0 ≤ A i * B i := fun i ↦ le_of_tendsto_of_tendsto tendsto_const_nhds
    (((continuous_apply i).continuousAt.tendsto.comp hA_lim).mul
      ((continuous_apply i).continuousAt.tendsto.comp hB_lim))
    (Eventually.of_forall fun q ↦ horth q i)
  have h_half_mem : ∀ (U V : Fin n → ℝ) (U_seq V_seq : ℕ → Fin n → ℝ),
      (∀ q, U_seq q ∈ phiLine (φ q) x y) → (∀ q, V_seq q ∈ phiLine (φ q) x y) →
      (∀ i : Fin n, 0 ≤ U i * V i) → Tendsto U_seq atTop (𝓝 U) →
      Tendsto V_seq atTop (𝓝 V) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      vecBoxplus U (t • V) ∈ limitLine x y := by
    intro U V U_seq V_seq hU_mem hV_mem hUV_orth hU_lim hV_lim t ht
    rw [← seqSetLimsup_phiLine_eq_limitLine hxy,
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq]
    let c : ℕ → ℝ := fun q ↦ phiAdd (φ q) 1 t
    let w : ℕ → Fin n → ℝ := fun q ↦ (1 / c q) • vecPhiAdd (φ q) (U_seq q) (t • V_seq q)
    have hc_lim : Tendsto c atTop (𝓝 1) := by
      have hbox1t : boxplus 1 t = 1 := by rw [boxplus_of_nonneg zero_le_one ht.1, max_eq_left ht.2]
      exact hbox1t ▸ (tendsto_phiAdd_boxplus 1 t).comp hφ.tendsto_atTop
    have hw_lim : Tendsto w atTop (𝓝 (vecBoxplus U (t • V))) := by
      have hw_vec : Tendsto (fun q ↦ vecPhiAdd (φ q) (U_seq q) (t • V_seq q)) atTop
          (𝓝 (vecBoxplus U (t • V))) := tendsto_pi_nhds.mpr fun i ↦ by
        have hUi := (continuous_apply i).continuousAt.tendsto.comp hU_lim
        have hVi := ((continuous_apply i).continuousAt.tendsto.comp hV_lim).const_mul t
        have hno : ¬ (U i = -(t * V i) ∧ U i ≠ 0) := fun ⟨heq, hne⟩ ↦ by
          have hsq : U i * (t * V i) = -(U i * U i) := by rw [heq]; ring
          have hnn : 0 ≤ U i * (t * V i) :=
            mul_left_comm (U i) t (V i) ▸ mul_nonneg ht.1 (hUV_orth i)
          nlinarith [sq_pos_of_ne_zero hne]
        simpa [vecPhiAdd_apply, vecBoxplus_apply, Pi.smul_apply, smul_eq_mul] using
          tendsto_phiAdd_of_tendsto_not_neg hφ.tendsto_atTop hUi hVi hno
      simpa only [w, one_div, inv_one, one_smul] using (hc_lim.inv₀ one_ne_zero).smul hw_vec
    refine ⟨φ, w, hφ, hw_lim, fun q ↦ ?_⟩
    have hc_pos : 0 < c q := (realOddRoot_pos_iff (φ q)).mpr
      (by linarith [realOddPow_one (φ q), realOddPow_nonneg_of (φ q) ht.1])
    refine phiConvexHull_pair_subset_phiLine (φ q) (hU_mem q) (hV_mem q)
      ((mem_phiConvexHull_pair_iff (φ q)).mpr ⟨1 / c q, t / c q,
        div_nonneg zero_le_one hc_pos.le, div_nonneg ht.1 hc_pos.le, ?_, ?_⟩)
    · apply realOddPow_injective (φ q)
      rw [realOddPow_phiAdd, realOddPow_one, realOddPow_div, realOddPow_div,
        ← add_div, ← realOddPow_phiAdd (φ q), div_self ((realOddPow_pos_iff (φ q)).mpr hc_pos).ne']
    · ext i; simp only [w, Pi.smul_apply, smul_eq_mul, vecPhiAdd_apply, mul_phiAdd]
      rw [show (1 / c q) * (t * V_seq q i) = t / c q * V_seq q i by ring]
  have h_cont : ∀ U V : Fin n → ℝ, (∀ i : Fin n, 0 ≤ U i * V i) →
      Continuous (fun t : unitInterval ↦ vecBoxplus U ((t : ℝ) • V)) := fun U V hUV ↦
    continuous_pi fun i ↦ (mul_nonneg_iff.mp (hUV i)).elim
      (fun ⟨hUi, hVi⟩ ↦ by
        rw [show (fun t : unitInterval ↦ vecBoxplus U ((t : ℝ) • V) i) =
            fun t : unitInterval ↦ max (U i) ((t : ℝ) * V i) from funext fun t ↦ by
          simp [vecBoxplus_apply, boxplus_of_nonneg hUi (mul_nonneg t.2.1 hVi)]]
        exact continuous_const.max (continuous_subtype_val.mul continuous_const))
      fun ⟨hUi, hVi⟩ ↦ by
        rw [show (fun t : unitInterval ↦ vecBoxplus U ((t : ℝ) • V) i) =
            fun t : unitInterval ↦ min (U i) ((t : ℝ) * V i) from funext fun t ↦ by
          simp [vecBoxplus_apply, boxplus_of_nonpos hUi (mul_nonpos_of_nonneg_of_nonpos t.2.1 hVi)]]
        exact continuous_const.min (continuous_subtype_val.mul continuous_const)
  let M : Fin n → ℝ := vecBoxplus A B
  have hJ1 : JoinedIn (limitLine x y) A M :=
    ⟨⟨⟨fun t ↦ vecBoxplus A ((t : ℝ) • B), h_cont A B horth_lim⟩, by ext i; simp, by simp [M]⟩,
      fun t ↦ h_half_mem A B A_seq B_seq hA_mem hB_mem horth_lim hA_lim hB_lim t t.2⟩
  have hJ2 : JoinedIn (limitLine x y) M B := by
    have hcont2 : Continuous (fun t : unitInterval ↦ vecBoxplus (((1 : ℝ) - t) • A) B) := by
      rw [show (fun t : unitInterval ↦ vecBoxplus (((1 : ℝ) - t) • A) B) =
          fun t : unitInterval ↦ vecBoxplus B (((1 : ℝ) - t) • A) from
        funext fun _ ↦ funext fun _ ↦ boxplus_comm _ _]
      exact (h_cont B A (fun i ↦ mul_comm (A i) (B i) ▸ horth_lim i)).comp
        ((continuous_const.sub continuous_subtype_val).subtype_mk fun t ↦
          ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩)
    refine ⟨⟨⟨fun t ↦ vecBoxplus (((1 : ℝ) - t) • A) B, hcont2⟩, by simp [M], by ext i; simp⟩,
      fun t ↦ ?_⟩
    convert h_half_mem B A B_seq A_seq hB_mem hA_mem (fun i ↦ mul_comm (A i) (B i) ▸ horth_lim i)
      hB_lim hA_lim (1 - t) ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ using 1
    ext i; exact boxplus_comm _ _
  exact hJ1.trans hJ2

private lemma same_sign_linear_crossing {a b t₁ t₂ : ℝ} (ht1 : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ht2 : t₂ ∈ Set.Icc (0 : ℝ) 1) (ht12 : t₁ ≤ t₂)
    (hcross : a * b < 0 → t₂ ≤ |a| / (|a| + |b|) ∨ |a| / (|a| + |b|) ≤ t₁) :
    0 ≤ ((1 - t₁) * a + t₁ * b) * ((1 - t₂) * a + t₂ * b) := by
  have hpos {a' b' : ℝ} (ha : 0 < a') (hb : b' < 0)
      (hsplit : t₂ ≤ |a'| / (|a'| + |b'|) ∨ |a'| / (|a'| + |b'|) ≤ t₁) :
      0 ≤ ((1 - t₁) * a' + t₁ * b') * ((1 - t₂) * a' + t₂ * b') := by
    have hab : 0 < a' - b' := sub_pos.mpr (hb.trans ha)
    have hτ : |a'| / (|a'| + |b'|) = a' / (a' - b') := by rw [abs_of_pos ha, abs_of_neg hb]; ring_nf
    have hlin (t : ℝ) : (1 - t) * a' + t * b' = (a' - b') * (a' / (a' - b') - t) := by
      field_simp [hab.ne']; ring
    rw [hτ] at hsplit; rw [hlin t₁, hlin t₂]
    exact hsplit.elim
      (fun hle ↦ mul_nonneg (mul_nonneg hab.le (sub_nonneg.mpr (ht12.trans hle)))
        (mul_nonneg hab.le (sub_nonneg.mpr hle)))
      fun hge ↦ mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hab.le (sub_nonpos.mpr hge))
        (mul_nonpos_of_nonneg_of_nonpos hab.le (sub_nonpos.mpr (hge.trans ht12)))
  by_cases hneg : a * b < 0
  · rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hpos ha hb (hcross hneg)
    · have h := hpos (neg_pos.mpr ha) (neg_lt_zero.mpr hb) (by simpa [abs_neg] using hcross hneg)
      linarith
  · rcases mul_nonneg_iff.mp (not_lt.mp hneg) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.2) ha) (mul_nonneg ht1.1 hb))
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ht2.2) ha) (mul_nonneg ht2.1 hb))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1.2) ha)
          (mul_nonpos_of_nonneg_of_nonpos ht1.1 hb))
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht2.2) ha)
          (mul_nonpos_of_nonneg_of_nonpos ht2.1 hb))

/-- Proposition (line 2013): `𝒟^∞(x, y)` is path-connected for all `x ≠ y`. -/
theorem isPathConnected_limitLine {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    IsPathConnected (limitLine x y) := by
  rw [isPathConnected_iff]; refine ⟨⟨x, left_mem_limitLine x y⟩, fun u hu v hv ↦ ?_⟩
  by_cases huv : u = v; · subst huv; exact JoinedIn.refl hu
  obtain ⟨u_seq, hu_lim, hu_ev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp
    (seqSetLiminf_phiLine_eq_limitLine hxy ▸ hu :
      u ∈ TopologicalSpace.seqSetLiminf (fun p ↦ phiLine p x y))
  obtain ⟨v_seq, hv_lim, hv_ev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp
    (seqSetLiminf_phiLine_eq_limitLine hxy ▸ hv :
      v ∈ TopologicalSpace.seqSetLiminf (fun p ↦ phiLine p x y))
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (hu_ev.and hv_ev)
  let τ : ℕ → Fin n → ℝ := fun p i ↦ if u_seq p i * v_seq p i < 0 then
    realOddPow p |u_seq p i| / (realOddPow p |u_seq p i| + realOddPow p |v_seq p i|) else 0
  let raw : ℕ → Fin (n + 2) → ℝ := fun p ↦ Fin.cons 0 (Fin.cons 1 (τ p))
  let σ : ℕ → Fin (n + 2) → ℝ := fun p ↦ raw p ∘ Tuple.sort (raw p)
  let w : ℕ → ℝ → Fin n → ℝ := fun p t ↦
    (vecPhi p n).symm ((1 - t) • vecPhi p n (u_seq p) + t • vecPhi p n (v_seq p))
  let γ : ℕ → Fin (n + 2) → Fin n → ℝ := fun p k ↦ w p (σ p k)
  have hτ_mem (p : ℕ) (i : Fin n) : τ p i ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [τ]; split_ifs with hlt
    · have hau : 0 < realOddPow p |u_seq p i| :=
        (realOddPow_pos_iff p).mpr (abs_pos.mpr fun h0 ↦ by simp [h0] at hlt)
      have hav : 0 < realOddPow p |v_seq p i| :=
        (realOddPow_pos_iff p).mpr (abs_pos.mpr fun h0 ↦ by simp [h0] at hlt)
      exact ⟨div_nonneg hau.le (add_pos hau hav).le,
        (div_le_one (add_pos hau hav)).mpr (le_add_of_nonneg_right hav.le)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hraw_mem (p : ℕ) (j : Fin (n + 2)) : raw p j ∈ Set.Icc (0 : ℝ) 1 := by
    cases j using Fin.cases with
    | zero => simp [raw]
    | succ j1 => cases j1 using Fin.cases with | zero => simp [raw] | succ i => exact hτ_mem p i
  have hσ_mono (p : ℕ) : Monotone (σ p) := Tuple.monotone_sort (raw p)
  have hσ_mem (p : ℕ) (k : Fin (n + 2)) : σ p k ∈ Set.Icc (0 : ℝ) 1 :=
    hraw_mem p (Tuple.sort (raw p) k)
  have hσ_zero (p : ℕ) : σ p 0 = 0 := by
    obtain ⟨k₀, hk₀⟩ := (Tuple.sort (raw p)).surjective 0
    exact le_antisymm ((hσ_mono p (Fin.zero_le k₀)).trans_eq (by dsimp [σ]; rw [hk₀]; simp [raw]))
      (hσ_mem p 0).1
  have hσ_last (p : ℕ) : σ p (Fin.last (n + 1)) = 1 := by
    obtain ⟨k₁, hk₁⟩ := (Tuple.sort (raw p)).surjective 1
    exact le_antisymm (hσ_mem p _).2 ((by dsimp [σ]; rw [hk₁]; simp [raw] :
      σ p k₁ = 1).symm.trans_le (hσ_mono p (Fin.le_last k₁)))
  have hw_bound (p : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
      |w p t i| ≤ max |u_seq p i| |v_seq p i| := by
    dsimp only [w]; rw [vecPhi_symm_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, vecPhi_apply, vecPhi_apply, abs_realOddRoot,
      ← realOddRoot_realOddPow p (max _ _), realOddRoot_le_realOddRoot_iff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1,
      abs_realOddPow, abs_realOddPow]
    nlinarith [ht.1, ht.2,
      (realOddPow_le_realOddPow_iff p).mpr (le_max_left |u_seq p i| |v_seq p i|),
      (realOddPow_le_realOddPow_iff p).mpr (le_max_right |u_seq p i| |v_seq p i|)]
  have bdd_coord {s : ℕ → Fin n → ℝ} {l : Fin n → ℝ} (hs : Tendsto s atTop (𝓝 l)) :
      ∃ M : ℝ, ∀ p (i : Fin n), |s p i| ≤ M :=
    let ⟨M, hM⟩ := hs.cauchySeq.isBounded_range.exists_norm_le
    ⟨max 0 M, fun p i ↦
      (norm_le_pi_norm (s p) i).trans ((hM (s p) ⟨p, rfl⟩).trans (le_max_right 0 M))⟩
  obtain ⟨Mu, hMu⟩ := bdd_coord hu_lim; obtain ⟨Mv, hMv⟩ := bdd_coord hv_lim
  let M : ℝ := max Mu Mv
  obtain ⟨γ_lim, _, ψ, hψ_mono, hγ_lim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc (a := -M) (b := M)).tendsto_subseq
      (x := fun m ↦ γ (m + p₀)) fun m k _ i _ ↦ abs_le.mp ((hw_bound (m + p₀)
        (hσ_mem (m + p₀) k) i).trans (max_le ((hMu _ i).trans (le_max_left _ _))
        ((hMv _ i).trans (le_max_right _ _))))
  let φ : ℕ → ℕ := fun m ↦ ψ m + p₀
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) p₀
  have hγ_k_lim (k : Fin (n + 2)) : Tendsto (fun m ↦ γ (φ m) k) atTop (𝓝 (γ_lim k)) :=
    (continuous_apply k).continuousAt.tendsto.comp hγ_lim
  have hγ_0 : γ_lim 0 = u := tendsto_nhds_unique (hγ_k_lim 0)
    ((funext fun m ↦ by dsimp only [γ, w]; rw [hσ_zero]; simp :
      (fun m ↦ γ (φ m) 0) = fun m ↦ u_seq (φ m)) ▸ hu_lim.comp hφ_mono.tendsto_atTop)
  have hγ_last : γ_lim (Fin.last (n + 1)) = v := tendsto_nhds_unique (hγ_k_lim (Fin.last (n + 1)))
    ((funext fun m ↦ by dsimp only [γ, w]; rw [hσ_last]; simp :
      (fun m ↦ γ (φ m) (Fin.last (n + 1))) = fun m ↦ v_seq (φ m)) ▸
        hv_lim.comp hφ_mono.tendsto_atTop)
  have hγ_phiLine (m : ℕ) (k : Fin (n + 2)) : γ (φ m) k ∈ phiLine (φ m) x y := by
    have hpair := hp₀ (φ m) (Nat.le_add_left p₀ (ψ m))
    exact phiConvexHull_pair_subset_phiLine (φ m) hpair.1 hpair.2
      ((phiConvexHull_pair_eq_segment (φ m) (u_seq (φ m)) (v_seq (φ m))).symm ▸
        ⟨_, (segment_eq_image ℝ (vecPhi (φ m) n (u_seq (φ m)))
          (vecPhi (φ m) n (v_seq (φ m)))).symm ▸ ⟨σ (φ m) k, hσ_mem (φ m) k, rfl⟩, rfl⟩)
  have hγ_orth (m : ℕ) (k : Fin (n + 1)) (i : Fin n) :
      0 ≤ γ (φ m) k.castSucc i * γ (φ m) k.succ i := by
    let p := φ m; let a := realOddPow p (u_seq p i); let b := realOddPow p (v_seq p i)
    let t₁ := σ p k.castSucc; let t₂ := σ p k.succ
    have hw_val (t : ℝ) : w p t i = realOddRoot p ((1 - t) * a + t * b) := by simp [w, a, b]
    change 0 ≤ w p t₁ i * w p t₂ i
    rw [hw_val t₁, hw_val t₂, ← realOddRoot_mul, realOddRoot_nonneg_iff]
    refine same_sign_linear_crossing (hσ_mem p k.castSucc) (hσ_mem p k.succ)
      (hσ_mono p (Fin.castSucc_le_succ k)) fun hneg ↦ ?_
    have hneg_uv : u_seq p i * v_seq p i < 0 := (mul_neg_iff.mp hneg).elim
      (fun ⟨ha, hb⟩ ↦ mul_neg_of_pos_of_neg ((realOddPow_pos_iff p).mp ha)
        ((realOddPow_neg_iff p).mp hb))
      fun ⟨ha, hb⟩ ↦ mul_neg_of_neg_of_pos ((realOddPow_neg_iff p).mp ha)
        ((realOddPow_pos_iff p).mp hb)
    obtain ⟨j₀, hj₀⟩ := (Tuple.sort (raw p)).surjective i.succ.succ
    have hτ_eq : τ p i = σ p j₀ := by
      change raw p (i.succ.succ) = raw p (Tuple.sort (raw p) j₀); rw [hj₀]
    rw [show τ p i = |a| / (|a| + |b|) by
      dsimp only [τ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg_uv h,
        abs_realOddPow, abs_realOddPow]] at *
    rcases le_or_gt t₂ (|a| / (|a| + |b|)) with h | h
    · exact Or.inl h
    · refine Or.inr (le_of_not_gt fun h1 ↦ ?_); rw [hτ_eq] at h h1
      have h1' := Fin.lt_def.mp ((hσ_mono p).reflect_lt h1)
      have h2' := Fin.lt_def.mp ((hσ_mono p).reflect_lt h)
      simp [Fin.castSucc, Fin.succ] at *; omega
  have hstep (k : Fin (n + 1)) := joinedIn_limitLine_of_sameOrthant_approx hxy hφ_mono
    (fun m ↦ hγ_phiLine m k.castSucc) (fun m ↦ hγ_phiLine m k.succ) (fun m ↦ hγ_orth m k)
    (hγ_k_lim k.castSucc) (hγ_k_lim k.succ)
  have hchain (m : ℕ) (hm : m ≤ n + 1) : JoinedIn (limitLine x y) (γ_lim 0) (γ_lim ⟨m, by omega⟩) :=
    Nat.rec (fun _ ↦ JoinedIn.refl (hγ_0 ▸ hu))
      (fun k ih hk ↦ (ih (Nat.le_of_succ_le hk)).trans (hstep ⟨k, by omega⟩)) m hm
  have hfinal := hchain (n + 1) le_rfl
  have hidx : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
  rwa [hγ_0, hidx, hγ_last] at hfinal

/-- Corollary `Portion` (line 2247): `Co^∞(x, y) ⊆ 𝒟^∞(x, y)`. -/
theorem boxSegment_subset_limitLine {n : ℕ} (x y : Fin n → ℝ) :
    boxSegment x y ⊆ limitLine x y := fun _ ⟨t, r, s, w, ht, hr, hs, hw, hmax, hz⟩ ↦
  ⟨t, r, s, w, (boxplus4_nonneg ht hr hs hw).trans hmax, hz⟩

/-- Remark (line 2254): `𝒟^∞(x, y)` need not be idempotent symmetric convex; for `x = (2, 1)`
and `y = (1, -1)`, `x ⊟ y` and `y ⊟ x` belong to `𝒟^∞(x, y)` while `(x ⊟ y) ⊞ (y ⊟ x) = 0`
does not. -/
theorem not_isIdempotentSymmConvex_limitLine_example :
    let x : Fin 2 → ℝ := ![2, 1]
    let y : Fin 2 → ℝ := ![1, -1]
    vecBoxminus x y ∈ limitLine x y ∧ vecBoxminus y x ∈ limitLine x y ∧
    vecBoxplus (vecBoxminus x y) (vecBoxminus y x) = 0 ∧ (0 : Fin 2 → ℝ) ∉ limitLine x y ∧
    ¬ IsIdempotentSymmConvex (limitLine x y) := by
  intro x y
  have hxmy : vecBoxminus x y = x := by
    ext i; fin_cases i <;> simp [x, y, vecBoxminus_apply, boxminus_def, boxplus_def]
  have hymx : vecBoxminus y x = -x := by
    ext i; fin_cases i <;> simp [x, y, vecBoxminus_apply, boxminus_def, boxplus_def]
  have hmem1 : vecBoxminus x y ∈ limitLine x y := by rw [hxmy]; exact left_mem_limitLine x y
  have hmem2 : vecBoxminus y x ∈ limitLine x y := by
    refine ⟨-1, 0, 1, 1, boxplus4_double_one_of_le_one (by norm_num : |(-1 : ℝ)| ≤ 1),
      funext fun i ↦ ?_⟩
    rw [hymx, vecBoxplus4_apply]; fin_cases i
    · change -2 = boxplus4 ((-1 : ℝ) * 2) ((0 : ℝ) * 2) ((1 : ℝ) * 1) ((1 : ℝ) * 1)
      rw [neg_mul, one_mul, zero_mul, one_mul,
        boxplus4_double_right (Or.inl (by norm_num)), boxplus_of_abs_gt (by norm_num)]
    · change -1 = boxplus4 ((-1 : ℝ) * 1) ((0 : ℝ) * 1) ((1 : ℝ) * (-1)) ((1 : ℝ) * (-1))
      rw [neg_mul, one_mul, zero_mul, one_mul,
        boxplus4_double_right (Or.inl (by norm_num)), boxplus_self]
  have hsum0 : vecBoxplus (vecBoxminus x y) (vecBoxminus y x) = 0 := by
    ext i; simp [vecBoxplus_apply, hxmy, hymx]
  have hzero_not : (0 : Fin 2 → ℝ) ∉ limitLine x y := by
    rintro ⟨t, r, s, w, hsum, hz⟩
    have h0 := boxplus4_sum_eq_zero_of_eq_zero (show boxplus4 (t * 2) (r * 2) s w = 0 by
      simpa [x, y, vecBoxplus4_apply] using (congrFun hz 0).symm)
    have h1 := boxplus4_sum_eq_zero_of_eq_zero (show boxplus4 t r (-s) (-w) = 0 by
      simpa [x, y, vecBoxplus4_apply] using (congrFun hz 1).symm)
    rw [(by linarith : r = -t), (by linarith : w = -s), boxplus4_cancel_all] at hsum
    norm_num at hsum
  refine ⟨hmem1, hmem2, hsum0, hzero_not, fun hconv ↦ ?_⟩
  have hmem0 := hconv _ hmem1 _ hmem2 1 ⟨zero_le_one, le_rfl⟩
  rw [one_smul, hsum0] at hmem0; exact hzero_not hmem0

/-- Counterexample showing Proposition (line 2258) requires `x ∈ Y` and `y ∈ Y`. -/
theorem not_limitLine_subset_of_isIdempotentSymmSubspace_without_mem :
    ∃ (Y : Set (Fin 2 → ℝ)) (x y : Fin 2 → ℝ),
      IsIdempotentSymmSubspace (K := ℝ) Y ∧ x ≠ y ∧ ¬ limitLine x y ⊆ Y := by
  refine ⟨{0}, ![1, 0], ![0, 0], fun a ha b hb t ↦ ?_,
    fun h ↦ by have := congrFun h 0; norm_num at this, fun hsub ↦ ?_⟩
  · simp only [mem_singleton_iff] at ha hb ⊢
    rw [ha, hb, real_pi_sadd, real_pi_ssmul, smul_zero]; ext i; simp
  · have hx := hsub (left_mem_limitLine (![1, 0] : Fin 2 → ℝ) ![0, 0])
    simp only [mem_singleton_iff] at hx; have := congrFun hx 0; norm_num at this

/-- Repaired Proposition (line 2258): if `Y ⊆ ℝⁿ` is an idempotent symmetric subspace containing
`x` and `y`, then `𝒟^∞(x, y) ⊆ Y`. -/
theorem limitLine_subset_of_isIdempotentSymmSubspace {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsIdempotentSymmSubspace (K := ℝ) Y) {x y : Fin n → ℝ} (hx : x ∈ Y) (hy : y ∈ Y) :
    limitLine x y ⊆ Y := by
  intro z ⟨t, r, s, w, _, hz⟩; rw [hz, vecBoxplus4_def]
  rw [show ![t • x, r • x, s • y, w • y] = fun i : Fin 4 ↦ ![t, r, s, w] i • ![x, x, y, y] i from
    funext fun i ↦ by fin_cases i <;> rfl]
  exact (isIdempotentSymmSubspace_iff_vecFsum_mem Y).mp hY 4 (by positivity) ![x, x, y, y]
    (fun i ↦ by fin_cases i <;> assumption) ![t, r, s, w]

/-- Four-term Maslov sum `a ⊞̃ b ⊞̃ c ⊞̃ d = ⊞̃_{i ∈ Fin 4} ![a, b, c, d] i` on `MaslovSymm`. -/
noncomputable def maslovBoxplus4 (a b c d : MaslovSymm) : MaslovSymm :=
  maslovFsum Finset.univ ![a, b, c, d]
theorem maslovBoxplus4_def (a b c d : MaslovSymm) :
    maslovBoxplus4 a b c d = maslovFsum Finset.univ ![a, b, c, d] := rfl
@[simp, grind =] theorem psiExp_maslovBoxplus4 (a b c d : MaslovSymm) :
    psiExp (maslovBoxplus4 a b c d) = boxplus4 (psiExp a) (psiExp b) (psiExp c) (psiExp d) := by
  rw [maslovBoxplus4_def, maslovFsum_def, psiExp_psiLog, boxplus4_def]
  exact fsum_congr fun i _ ↦ by fin_cases i <;> rfl
@[simp, grind =] theorem maslovBoxplus4_psiLog (a b c d : ℝ) :
    maslovBoxplus4 (psiLog a) (psiLog b) (psiLog c) (psiLog d) = psiLog (boxplus4 a b c d) := by
  apply psiLog.symm.injective; simp
/-- Coordinatewise Maslov scalar multiplication on `Fin n → MaslovSymm`. -/
noncomputable def vecMaslovOtimes (t : MaslovSymm) {n : ℕ} (z : Fin n → MaslovSymm) :
    Fin n → MaslovSymm := fun i ↦ maslovOtimes t (z i)
theorem vecMaslovOtimes_def (t : MaslovSymm) {n : ℕ} (z : Fin n → MaslovSymm) :
    vecMaslovOtimes t z = fun i ↦ maslovOtimes t (z i) := rfl
@[simp, grind =] theorem vecMaslovOtimes_apply (t : MaslovSymm) {n : ℕ} (z : Fin n → MaslovSymm)
    (i : Fin n) : vecMaslovOtimes t z i = maslovOtimes t (z i) := rfl
/-- Coordinatewise four-term Maslov sum on `Fin n → MaslovSymm`. -/
noncomputable def vecMaslovBoxplus4 {n : ℕ} (a b c d : Fin n → MaslovSymm) :
    Fin n → MaslovSymm := fun i ↦ maslovBoxplus4 (a i) (b i) (c i) (d i)
theorem vecMaslovBoxplus4_def {n : ℕ} (a b c d : Fin n → MaslovSymm) :
    vecMaslovBoxplus4 a b c d = fun i ↦ maslovBoxplus4 (a i) (b i) (c i) (d i) := rfl
@[simp, grind =] theorem vecMaslovBoxplus4_apply {n : ℕ} (a b c d : Fin n → MaslovSymm)
    (i : Fin n) : vecMaslovBoxplus4 a b c d i = maslovBoxplus4 (a i) (b i) (c i) (d i) := rfl
/-- The Maslov algebraic limit line `𝒟̃^∞(z, u)` in `Fin n → MaslovSymm` (line 2267), where
`maslovPos 0 = 1_{𝕄̃}` is the multiplicative identity. -/
noncomputable def maslovLimitLine {n : ℕ} (z u : Fin n → MaslovSymm) :
    Set (Fin n → MaslovSymm) :=
  {v | ∃ t r s w : MaslovSymm, maslovBoxplus4 t r s w = maslovPos 0 ∧
    v = vecMaslovBoxplus4 (vecMaslovOtimes t z) (vecMaslovOtimes r z)
      (vecMaslovOtimes s u) (vecMaslovOtimes w u)}
theorem maslovLimitLine_def {n : ℕ} (z u : Fin n → MaslovSymm) : maslovLimitLine z u =
    {v | ∃ t r s w : MaslovSymm, maslovBoxplus4 t r s w = maslovPos 0 ∧
      v = vecMaslovBoxplus4 (vecMaslovOtimes t z) (vecMaslovOtimes r z)
        (vecMaslovOtimes s u) (vecMaslovOtimes w u)} := rfl
@[simp, grind =] theorem mem_maslovLimitLine_iff {n : ℕ} {z u v : Fin n → MaslovSymm} :
    v ∈ maslovLimitLine z u ↔ ∃ t r s w : MaslovSymm, maslovBoxplus4 t r s w = maslovPos 0 ∧
      v = vecMaslovBoxplus4 (vecMaslovOtimes t z) (vecMaslovOtimes r z)
        (vecMaslovOtimes s u) (vecMaslovOtimes w u) := Iff.rfl
theorem mem_maslovLimitLine_iff_psiExp {n : ℕ} {z u v : Fin n → MaslovSymm} :
    v ∈ maslovLimitLine z u ↔
      (fun i ↦ psiExp (v i)) ∈ limitLine (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (u i)) := by
  refine ⟨fun ⟨t, r, s, w, hsum, hv⟩ ↦ ⟨psiExp t, psiExp r, psiExp s, psiExp w,
      by simpa only [psiExp_maslovBoxplus4, psiExp_maslovPos, Real.exp_zero] using
        congrArg psiExp hsum,
      funext fun i ↦ by
        simpa only [vecMaslovBoxplus4_apply, vecMaslovOtimes_apply, psiExp_maslovBoxplus4,
          psiExp_maslovOtimes, vecBoxplus4_apply, Pi.smul_apply, smul_eq_mul] using
          congrArg psiExp (congrFun hv i)⟩,
    fun ⟨t, r, s, w, hsum, hv⟩ ↦ ⟨psiLog t, psiLog r, psiLog s, psiLog w,
      by rw [maslovBoxplus4_psiLog, hsum, psiLog_one],
      funext fun i ↦ psiLog.symm.injective <| by
        simpa only [psiLog_symm_apply, vecMaslovBoxplus4_apply, vecMaslovOtimes_apply,
          psiExp_maslovBoxplus4, psiExp_maslovOtimes, psiExp_psiLog, vecBoxplus4_apply,
          Pi.smul_apply, smul_eq_mul] using congrFun hv i⟩⟩
/-- The coordinatewise isomorphism `ψ_ln` maps `𝒟^∞(x, y)` onto `𝒟̃^∞(ψ_ln(x), ψ_ln(y))`. -/
theorem psiLog_image_limitLine {n : ℕ} (x y : Fin n → ℝ) :
    (fun z i ↦ psiLog (z i)) '' limitLine x y =
      maslovLimitLine (fun i ↦ psiLog (x i)) (fun i ↦ psiLog (y i)) := by
  ext v; simp only [Set.mem_image, mem_maslovLimitLine_iff_psiExp]
  exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ by simpa only [psiExp_psiLog] using hw,
    fun hv ↦ ⟨fun i ↦ psiExp (v i), by simpa only [psiExp_psiLog] using hv, by ext i; simp⟩⟩
/-- Path-connectedness of `𝒟̃^∞(z, u)` in `Fin n → MaslovSymm` when `z ≠ u`. -/
theorem isPathConnected_maslovLimitLine {n : ℕ} {z u : Fin n → MaslovSymm} (hzu : z ≠ u) :
    IsPathConnected (maslovLimitLine z u) := by
  let h : (Fin n → ℝ) ≃ₜ (Fin n → MaslovSymm) := Homeomorph.piCongrRight fun _ ↦ psiLogHomeomorph
  have hne : (fun i ↦ psiExp (z i)) ≠ (fun i ↦ psiExp (u i)) := fun heq ↦
    hzu (funext fun i ↦ psiLog.symm.injective (congrFun heq i))
  have himg : h '' limitLine (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (u i)) =
      maslovLimitLine z u := by
    rw [show h '' limitLine (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (u i)) =
      (fun x i ↦ psiLog (x i)) '' limitLine (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (u i)) from rfl,
      psiLog_image_limitLine]
    simp only [psiLog_psiExp]
  rw [← himg]; exact h.isPathConnected_image.mpr (isPathConnected_limitLine hne)
end GeometryAndSubspaces

/-! ### Half-lines and inclusion properties (Section 4.2, lines 2272–2448) -/
section HalfLines
/-- The disagreement coordinate set `I = {i ∈ Fin n | x i ≠ y i}`. -/
noncomputable def diffSupport {n : ℕ} (x y : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter _ (fun i ↦ x i ≠ y i) (Classical.decPred _) Finset.univ
theorem diffSupport_def {n : ℕ} (x y : Fin n → ℝ) :
    diffSupport x y = @Finset.filter _ (fun i ↦ x i ≠ y i) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_diffSupport {n : ℕ} {x y : Fin n → ℝ} {i : Fin n} :
    i ∈ diffSupport x y ↔ x i ≠ y i := by rw [diffSupport_def]; simp
/-- The agreement coordinate set `J = [n] \ I = {i ∈ Fin n | x i = y i}`. -/
noncomputable def agreeSupport {n : ℕ} (x y : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter _ (fun i ↦ x i = y i) (Classical.decPred _) Finset.univ
theorem agreeSupport_def {n : ℕ} (x y : Fin n → ℝ) :
    agreeSupport x y = @Finset.filter _ (fun i ↦ x i = y i) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_agreeSupport {n : ℕ} {x y : Fin n → ℝ} {i : Fin n} :
    i ∈ agreeSupport x y ↔ x i = y i := by rw [agreeSupport_def]; simp
theorem agreeSupport_eq_sdiff {n : ℕ} (x y : Fin n → ℝ) :
    agreeSupport x y = Finset.univ \ diffSupport x y := by ext i; simp
theorem agreeSupport_comm {n : ℕ} (x y : Fin n → ℝ) : agreeSupport x y = agreeSupport y x := by
  ext i; simp [eq_comm]
theorem diffSupport_comm {n : ℕ} (x y : Fin n → ℝ) : diffSupport x y = diffSupport y x := by
  ext i; simp [ne_comm]
/-- Coordinate projection `x_[S] = ∑_{k ∈ S} x_k e_k` restricting `x` to indices in `S`. -/
noncomputable def projCoords {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then x i else 0
theorem projCoords_def {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    projCoords S x = fun i ↦ if i ∈ S then x i else 0 := rfl
@[simp, grind =] theorem projCoords_apply {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (i : Fin n) : projCoords S x i = if i ∈ S then x i else 0 := rfl
theorem projCoords_eq_sum_single {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    projCoords S x = ∑ k ∈ S, x k • Pi.single k (1 : ℝ) := by
  ext i; simp [projCoords_apply, Finset.sum_apply, Pi.single_apply]
@[simp] theorem projCoords_empty {n : ℕ} (x : Fin n → ℝ) : projCoords ∅ x = 0 := by ext i; simp
theorem projCoords_agreeSupport_comm {n : ℕ} (x y : Fin n → ℝ) :
    projCoords (agreeSupport x y) x = projCoords (agreeSupport x y) y := by
  ext i; simp only [projCoords_apply, mem_agreeSupport]; split_ifs with h <;> [exact h; rfl]
/-- The upper half-line component `𝒟_+(x, y) = x_[J] + {t • (x ⊟ y) | 1 ≤ t}`. -/
noncomputable def upperHalfLine {n : ℕ} (x y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ t : ℝ, 1 ≤ t ∧ z = projCoords (agreeSupport x y) x + t • vecBoxminus x y}
theorem upperHalfLine_def {n : ℕ} (x y : Fin n → ℝ) : upperHalfLine x y =
    {z | ∃ t : ℝ, 1 ≤ t ∧ z = projCoords (agreeSupport x y) x + t • vecBoxminus x y} := rfl
@[simp, grind =] theorem mem_upperHalfLine_iff {n : ℕ} {x y z : Fin n → ℝ} : z ∈ upperHalfLine x y ↔
    ∃ t : ℝ, 1 ≤ t ∧ z = projCoords (agreeSupport x y) x + t • vecBoxminus x y := Iff.rfl
/-- The lower half-line component `𝒟_-(x, y) = x_[J] + {t • (y ⊟ x) | 1 ≤ t}`. -/
noncomputable def lowerHalfLine {n : ℕ} (x y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ t : ℝ, 1 ≤ t ∧ z = projCoords (agreeSupport x y) x + t • vecBoxminus y x}
theorem lowerHalfLine_def {n : ℕ} (x y : Fin n → ℝ) : lowerHalfLine x y =
    {z | ∃ t : ℝ, 1 ≤ t ∧ z = projCoords (agreeSupport x y) x + t • vecBoxminus y x} := rfl
@[simp, grind =] theorem mem_lowerHalfLine_iff {n : ℕ} {x y z : Fin n → ℝ} : z ∈ lowerHalfLine x y ↔
    ∃ t : ℝ, 1 ≤ t ∧ z = projCoords (agreeSupport x y) x + t • vecBoxminus y x := Iff.rfl
theorem upperHalfLine_eq_of_agreeSupport_empty {n : ℕ} {x y : Fin n → ℝ}
    (hJ : agreeSupport x y = ∅) :
    upperHalfLine x y = {z | ∃ t : ℝ, 1 ≤ t ∧ z = t • vecBoxminus x y} := by ext z; simp [hJ]
theorem lowerHalfLine_eq_of_agreeSupport_empty {n : ℕ} {x y : Fin n → ℝ}
    (hJ : agreeSupport x y = ∅) :
    lowerHalfLine x y = {z | ∃ t : ℝ, 1 ≤ t ∧ z = t • vecBoxminus y x} := by ext z; simp [hJ]
theorem lowerHalfLine_eq_upperHalfLine_swap {n : ℕ} (x y : Fin n → ℝ) :
    lowerHalfLine x y = upperHalfLine y x := by
  ext z; simp only [mem_lowerHalfLine_iff, mem_upperHalfLine_iff]
  rw [projCoords_agreeSupport_comm x y, agreeSupport_comm x y]

/-- Unified inclusion `𝒟_+(x, y) ⊆ 𝒟^∞(x, y)`. -/
theorem upperHalfLine_subset_limitLine {n : ℕ} (x y : Fin n → ℝ) :
    upperHalfLine x y ⊆ limitLine x y := by
  intro z ⟨t, ht, hz⟩
  refine ⟨t, 1, 0, -t, by rw [boxplus4_swap_13, boxplus4_cancel_pair, zero_boxplus],
    funext fun i ↦ ?_⟩
  rw [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecBoxminus_apply, vecBoxplus4_apply,
    projCoords_apply]
  simp only [Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, mem_agreeSupport]
  by_cases hi : x i = y i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hi, boxminus_self, mul_zero, add_zero,
      boxplus4_swap_13, neg_mul, boxplus4_cancel_pair, zero_boxplus]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_add]
    rcases ht.eq_or_lt with rfl | hlt
    · rw [one_mul, neg_one_mul, boxminus_def, one_mul]
      exact (boxplus4_double_left (Or.inl fun h ↦ hi (by linarith))).symm
    · have hpos : 0 < t := zero_lt_one.trans hlt; rw [boxminus_def, neg_mul]
      rcases lt_trichotomy |x i| |y i| with h_lt | h_eq | h_gt
      · have hy_pos : 0 < |y i| := (abs_nonneg (x i)).trans_lt h_lt
        rw [boxplus_of_abs_lt (by simpa [abs_neg] using h_lt), mul_neg, boxplus4_rev]; symm
        exact boxplus4_of_abs_gt_others
          (by rw [abs_zero, abs_neg, abs_mul, abs_of_pos hpos]; positivity)
          (by rw [abs_neg, abs_mul, abs_of_pos hpos]
              exact h_lt.trans (lt_mul_of_one_lt_left hy_pos hlt))
          (by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hpos]
              exact mul_lt_mul_of_pos_left h_lt hpos)
      · have hy_neg : y i = -x i :=
          (abs_eq_abs.mp h_eq).elim (fun h ↦ absurd h hi) fun h ↦ by linarith
        have hx_pos : 0 < |x i| := abs_pos.mpr fun h0 ↦ hi (by rw [hy_neg, h0, neg_zero])
        rw [hy_neg, neg_neg, boxplus_self, mul_neg, neg_neg]; symm
        exact boxplus4_self_of_abs_lt
          (by rw [abs_mul, abs_of_pos hpos]; exact lt_mul_of_one_lt_left hx_pos hlt)
          (by rw [abs_zero, abs_mul, abs_of_pos hpos]; exact mul_pos hpos hx_pos)
      · have hx_pos : 0 < |x i| := (abs_nonneg (y i)).trans_lt h_gt
        rw [boxplus_of_abs_gt (by simpa [abs_neg] using h_gt)]; symm
        exact boxplus4_of_abs_gt_others
          (by rw [abs_mul, abs_of_pos hpos]; exact lt_mul_of_one_lt_left hx_pos hlt)
          (by rw [abs_zero, abs_mul, abs_of_pos hpos]; positivity)
          (by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hpos]
              exact mul_lt_mul_of_pos_left h_gt hpos)

/-- Unified inclusion `𝒟_-(x, y) ⊆ 𝒟^∞(x, y)`. -/
theorem lowerHalfLine_subset_limitLine {n : ℕ} (x y : Fin n → ℝ) :
    lowerHalfLine x y ⊆ limitLine x y := by
  rw [lowerHalfLine_eq_upperHalfLine_swap, limitLine_comm]; exact upperHalfLine_subset_limitLine y x

/-- Canonical coordinate decomposition (line 2292):
`𝒟^∞(x, y) = x_[J] + 𝒟^∞(x_[I], y_[I])`. -/
theorem limitLine_eq_projCoords_add_diffSupport {n : ℕ} (x y : Fin n → ℝ) :
    limitLine x y =
      {z | ∃ v ∈ limitLine (projCoords (diffSupport x y) x) (projCoords (diffSupport x y) y),
        (∀ j ∈ agreeSupport x y, v j = 0) ∧ z = projCoords (agreeSupport x y) x + v} := by
  have hzero : boxplus4 0 0 0 0 = 0 := by simpa using boxplus4_cancel_all 0 0
  have hcoord (t r s w : ℝ) (hsum : boxplus4 t r s w = 1) (i : Fin n) :
      boxplus4 (t * x i) (r * x i) (s * y i) (w * y i) = projCoords (agreeSupport x y) x i +
        boxplus4 (t * projCoords (diffSupport x y) x i) (r * projCoords (diffSupport x y) x i)
          (s * projCoords (diffSupport x y) y i) (w * projCoords (diffSupport x y) y i) := by
    rw [projCoords_apply]; simp only [mem_agreeSupport, projCoords_apply, mem_diffSupport]
    by_cases hi : x i = y i
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        ite_eq_right_iff.mpr fun h ↦ absurd hi h, mul_zero]
      rw [hzero, add_zero, hi, mul_comm t, mul_comm r, mul_comm s, mul_comm w,
        ← mul_boxplus4, hsum, mul_one]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  ext z; refine ⟨fun ⟨t, r, s, w, hsum, hz⟩ ↦ ?_, fun ⟨v, ⟨t, r, s, w, hsum, hv⟩, _, hz⟩ ↦
    ⟨t, r, s, w, hsum, funext fun i ↦ by
      rw [hz, Pi.add_apply, hv, vecBoxplus4_apply, vecBoxplus4_apply]
      simpa only [Pi.smul_apply, smul_eq_mul] using (hcoord t r s w hsum i).symm⟩⟩
  refine ⟨vecBoxplus4 (t • projCoords (diffSupport x y) x) (r • projCoords (diffSupport x y) x)
      (s • projCoords (diffSupport x y) y) (w • projCoords (diffSupport x y) y),
    ⟨t, r, s, w, hsum, rfl⟩, fun j hj ↦ ?_, funext fun i ↦ ?_⟩
  · have hj' : j ∉ diffSupport x y := by simpa using hj
    simp only [vecBoxplus4_apply, Pi.smul_apply, smul_eq_mul, projCoords_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj', mul_zero, hzero]
  · rw [hz, Pi.add_apply, vecBoxplus4_apply]
    simpa only [vecBoxplus4_apply, Pi.smul_apply, smul_eq_mul] using hcoord t r s w hsum i

/-- Proposition `linex` (line 2275, parts `(a)` and `(b)`): the lower and upper half-lines with
offset `x_[J]` (reducing to `{t • (y ⊟ x) | 1 ≤ t}` and `{t • (x ⊟ y) | 1 ≤ t}` when `J = ∅`) are
contained in `𝒟^∞(x, y)`. -/
theorem prop_linex {n : ℕ} (x y : Fin n → ℝ) :
    (agreeSupport x y = ∅ →
      {z | ∃ t : ℝ, 1 ≤ t ∧ z = t • vecBoxminus y x} ⊆ limitLine x y ∧
      {z | ∃ t : ℝ, 1 ≤ t ∧ z = t • vecBoxminus x y} ⊆ limitLine x y) ∧
    ((agreeSupport x y).Nonempty →
      lowerHalfLine x y ⊆ limitLine x y ∧ upperHalfLine x y ⊆ limitLine x y) :=
  ⟨fun hJ ↦ ⟨lowerHalfLine_eq_of_agreeSupport_empty hJ ▸ lowerHalfLine_subset_limitLine x y,
      upperHalfLine_eq_of_agreeSupport_empty hJ ▸ upperHalfLine_subset_limitLine x y⟩,
    fun _ ↦ ⟨lowerHalfLine_subset_limitLine x y, upperHalfLine_subset_limitLine x y⟩⟩

/-- Example (line 2418, restricted to `t ≥ 1`): explicit half-line decomposition for
`x = (3, -2, 1)` and `y = (1, -1, 1)` in `ℝ³`. -/
theorem expl_halfLine_3d :
    let x : Fin 3 → ℝ := ![3, -2, 1]
    let y : Fin 3 → ℝ := ![1, -1, 1]
    diffSupport x y = {0, 1} ∧ agreeSupport x y = {2} ∧
    vecBoxminus x y = ![3, -2, 0] ∧ vecBoxminus y x = ![-3, 2, 0] ∧
    projCoords (agreeSupport x y) x = ![0, 0, 1] ∧
    upperHalfLine x y = {z | ∃ t : ℝ, 1 ≤ t ∧ z = ![3 * t, -2 * t, 1]} ∧
    lowerHalfLine x y = {z | ∃ t : ℝ, 1 ≤ t ∧ z = ![-3 * t, 2 * t, 1]} ∧
    upperHalfLine x y ⊆ limitLine x y ∧ lowerHalfLine x y ⊆ limitLine x y := by
  intro x y
  have hI : diffSupport x y = {0, 1} := by ext i; fin_cases i <;> simp [x, y]
  have hJ : agreeSupport x y = {2} := by ext i; fin_cases i <;> simp [x, y]
  have hxmy : vecBoxminus x y = ![3, -2, 0] := by
    ext i; fin_cases i <;> simp [x, y, vecBoxminus_apply, boxminus_def, boxplus_def]
  have hymx : vecBoxminus y x = ![-3, 2, 0] := by
    ext i; fin_cases i <;> simp [x, y, vecBoxminus_apply, boxminus_def, boxplus_def]
  have hproj : projCoords (agreeSupport x y) x = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [x, hJ]
  have hu_eq : upperHalfLine x y = {z | ∃ t : ℝ, 1 ≤ t ∧ z = ![3 * t, -2 * t, 1]} := by
    ext z; simp only [mem_upperHalfLine_iff, Set.mem_ofPred_eq]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩ <;>
      · rw [hz, hproj, hxmy]; ext i; fin_cases i <;> simp <;> ring
  have hl_eq : lowerHalfLine x y = {z | ∃ t : ℝ, 1 ≤ t ∧ z = ![-3 * t, 2 * t, 1]} := by
    ext z; simp only [mem_lowerHalfLine_iff, Set.mem_ofPred_eq]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩ <;>
      · rw [hz, hproj, hymx]; ext i; fin_cases i <;> simp <;> ring
  exact ⟨hI, hJ, hxmy, hymx, hproj, hu_eq, hl_eq,
    upperHalfLine_subset_limitLine x y, lowerHalfLine_subset_limitLine x y⟩

end HalfLines

end Papers.arxiv_2401_07317
