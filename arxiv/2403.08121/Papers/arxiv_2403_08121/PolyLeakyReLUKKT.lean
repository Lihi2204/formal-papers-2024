module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v3), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.PolyLeakyReLURankOne

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rank-One KKT Characterization for Polynomial Leaky ReLU Networks (Theorem 4)

Necessary and sufficient conditions (Theorem 4) for a rank-one hidden weight configuration
$\overline{\mathbf{W}}_{1:L} = (\mathbf{a}_1 \mathbf{b}_1^\top, \dots,
\mathbf{a}_{L-1} \mathbf{b}_{L-1}^\top, \overline{\mathbf{w}}^\top)$ with balanced factors
$\|\mathbf{a}_l\|_2 = \|\mathbf{b}_l\|_2$ to be a non-zero sphere-constrained KKT point of the
feed-forward Neural Correlation Function with polynomial Leaky ReLU activation
$\sigma(x) = \max(x, \alpha x)^p$ ($p \ge 2$), formalizing `arXiv:2403.08121v3`, together with a
concrete multi-dimensional Squared-ReLU witness.

## Main declarations

- `thm_poly_leaky_relu_kkt_ne_one`, `thm_poly_leaky_relu_kkt_ne_one_smooth`
- `thm_poly_leaky_relu_kkt_eq_one`, `thm_poly_leaky_relu_kkt_eq_one_smooth`
- `exists_nonvacuous_poly_leaky_relu_kkt`

## Source correspondence

- Rank-one KKT characterization for polynomial Leaky ReLU
  (`main.tex`, lines 305–325), proved in Appendix C.3
  (`main.tex`, lines 1514–1837): `thm_poly_leaky_relu_kkt_ne_one`,
  `thm_poly_leaky_relu_kkt_eq_one`, `thm_poly_leaky_relu_kkt_ne_one_smooth`,
  `thm_poly_leaky_relu_kkt_eq_one_smooth`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma mat_smul {L : ℕ} {dims : Fin (L + 1) → ℕ} (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

/-! ### 1. Rank-One KKT Helpers -/

private lemma geomSum_eq_sum_fin (p L : ℕ) :
    (∑ j : Fin L, (p : ℝ) ^ (L - 1 - j.1)) = geomSum p L := by
  induction L with
  | zero => simp [geomSum_def]
  | succ k ih =>
    rw [Fin.sum_univ_succ, geomSum_def, Finset.sum_range_succ, ← geomSum_def, ← ih]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, add_comm]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show k + 1 - 1 - (j.1 + 1) = k - 1 - j.1 by omega]

private lemma rpow_one_fourth_pow_four {c : ℝ} (hc : 0 ≤ c) : (c ^ (1 / 4 : ℝ)) ^ 4 = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

private lemma fin_sum_unique_zero {N : ℕ} (hN : N = 1) (g : Fin N → ℝ) :
    (∑ r, g r) = g ⟨0, by omega⟩ := by
  rw [show (Finset.univ : Finset (Fin N)) = {⟨0, by omega⟩} by
    ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq r.2 hN)), Finset.sum_singleton]

private noncomputable def alignDenom (p m : ℕ) (l : Fin (m + 1)) : ℝ :=
  if l = Fin.last m then ((p : ℝ) * geomSum p (m + 2)) ^ (1 / 4 : ℝ) else (p : ℝ) ^ (1 / 4 : ℝ)

private lemma alignDenom_pos {p : ℕ} (hp : 2 ≤ p) (m : ℕ) (l : Fin (m + 1)) :
    0 < alignDenom p m l := by
  have : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have : 0 < geomSum p (m + 2) := geomSum_pos (by omega)
  simp only [alignDenom]; split_ifs <;> positivity

private lemma alignDenom_castSucc (p m : ℕ) (k : Fin m) :
    alignDenom p m k.castSucc = (p : ℝ) ^ (1 / 4 : ℝ) := by
  simp [alignDenom, show k.castSucc ≠ Fin.last m from
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega]

section RankOneKKT

variable {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
  {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
  {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
  (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))

private lemma frob_sq_rankOne_castSucc (l : Fin (m + 1)) :
    (∑ r, ∑ c, ((rankOneWeights a b wBar).mat l.castSucc r c) ^ 2) = ‖a l‖ ^ 2 * ‖b l‖ ^ 2 := by
  rw [rankOneWeights_mat_castSucc, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by simp [vecOuter_apply, mul_pow]

private lemma frob_sq_rankOne_last (hOut : dims (Fin.last (m + 2)) = 1) :
    (∑ r, ∑ c, ((rankOneWeights a b wBar).mat (Fin.last (m + 1)) r c) ^ 2) = ‖wBar‖ ^ 2 := by
  rw [fin_sum_unique_zero (by simpa using hOut), rankOneWeights_mat_last,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun c _ ↦ by simp

private lemma deriv_iterate_mul_gammaBar {α : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hfac : HasRankOneFactorization α a b) (l : Fin (m + 1)) (s : ℝ) :
    deriv ((polyLeakyReLU α p)^[m - l.1]) (gammaBar p a b wBar l * s) *
      gammaBar p a b wBar l = (gammaBar p a b wBar l) ^ (p ^ (m - l.1)) *
        deriv ((polyLeakyReLU α p)^[m - l.1]) s := by
  let g := gammaBar p a b wBar l; let F := (polyLeakyReLU α p)^[m - l.1]
  have hF := (contDiff_iterate_polyLeakyReLU α hp (m - l.1)).differentiable one_ne_zero
  have h1 := (hF (g * s)).hasDerivAt.comp s (by simpa using (hasDerivAt_id s).const_mul g)
  have h2 : HasDerivAt (fun t : ℝ ↦ F (g * t)) (g ^ (p ^ (m - l.1)) * deriv F s) s := by
    rw [show (fun t : ℝ ↦ F (g * t)) = fun t ↦ g ^ (p ^ (m - l.1)) * F t from funext fun t ↦
      iterate_sigma_mul_gammaBar wBar hfac l (m - l.1) (fun hl ↦ by simp [hl]) t]
    exact (hF s).hasDerivAt.const_mul _
  exact h1.unique h2

private lemma deriv_iterate_comp_sigma {α : ℝ} {p : ℕ} (hp : 2 ≤ p) (q : ℕ) (s : ℝ) :
    deriv ((polyLeakyReLU α p)^[q]) (polyLeakyReLU α p s) * deriv (polyLeakyReLU α p) s =
      deriv ((polyLeakyReLU α p)^[q + 1]) s := by
  have hq := (contDiff_iterate_polyLeakyReLU α hp q).differentiable one_ne_zero
  have hσ := (contDiff_polyLeakyReLU_of_two_le α hp).differentiable one_ne_zero
  rw [show (polyLeakyReLU α p)^[q + 1] = fun x ↦ (polyLeakyReLU α p)^[q] (polyLeakyReLU α p x) from
    funext (Function.iterate_succ_apply _ q)]
  exact ((hq _).hasDerivAt.comp s (hσ s).hasDerivAt).deriv.symm

private lemma gammaBar_zero_mul_layer0_sum {α : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hfac : HasRankOneFactorization α a b) (X : Fin n → ES (dims 0)) (y : ES n)
    (c₀ : Fin (dims (0 : Fin (m + 1)).castSucc.castSucc)) :
    gammaBar p a b wBar 0 * hiddenColGradFactor α p a b wBar X y 0 c₀ =
      totalScale p a b wBar *
        (gradient (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0)).ofLp c₀ := by
  let b0 : ES (dims 0) := b 0; let c0' : Fin (dims 0) := c₀
  change gammaBar p a b wBar 0 * _ = totalScale p a b wBar *
    (gradient (reducedNCF (polyLeakyReLU α p) (m + 1) X y) b0).ofLp c0'
  rw [hiddenColGradFactor_def, grad_reducedNCF_ofLp α hp (m + 1) X y b0 c0', Finset.mul_sum,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := deriv_iterate_mul_gammaBar wBar hp hfac 0 (polyLeakyReLU α p ⟪X i, b0⟫_ℝ)
  have hmid := midScale_eq_totalScale p a b wBar 0
  simp only [lowerScale_zero, one_mul, Fin.val_zero, Nat.sub_zero] at hmid hd
  have hact0 : ffHiddenAct (polyLeakyReLU α p) (rankOneWeights a b wBar) (X i)
      (0 : Fin (m + 1)).castSucc.castSucc = X i := ffHiddenAct_zero _ _ (X i)
  have hin0 : ⟪b 0, ffHiddenAct (polyLeakyReLU α p) (rankOneWeights a b wBar) (X i)
      (0 : Fin (m + 1)).castSucc.castSucc⟫_ℝ = ⟪X i, b0⟫_ℝ := by
    rw [hact0]; exact real_inner_comm (X i) b0
  rw [hin0, hact0, Fin.val_zero, Nat.sub_zero]
  change gammaBar p a b wBar 0 * (y.ofLp i * upperScale p a b wBar 0 *
      deriv ((polyLeakyReLU α p)^[m])
        (gammaBar p a b wBar 0 * polyLeakyReLU α p ⟪X i, b0⟫_ℝ) *
      deriv (polyLeakyReLU α p) ⟪X i, b0⟫_ℝ * (X i).ofLp c0') = _
  calc gammaBar p a b wBar 0 * _ = y.ofLp i * upperScale p a b wBar 0 *
        (deriv ((polyLeakyReLU α p)^[m]) (gammaBar p a b wBar 0 * polyLeakyReLU α p ⟪X i, b0⟫_ℝ) *
          gammaBar p a b wBar 0) * deriv (polyLeakyReLU α p) ⟪X i, b0⟫_ℝ * (X i).ofLp c0' := by
        ring
    _ = y.ofLp i * (upperScale p a b wBar 0 * (gammaBar p a b wBar 0) ^ (p ^ m)) *
        (deriv ((polyLeakyReLU α p)^[m]) (polyLeakyReLU α p ⟪X i, b0⟫_ℝ) *
          deriv (polyLeakyReLU α p) ⟪X i, b0⟫_ℝ) * (X i).ofLp c0' := by rw [hd]; ring
    _ = _ := by rw [hmid, deriv_iterate_comp_sigma (α := α) hp m ⟪X i, b0⟫_ℝ]; ring

private noncomputable def hiddenMidSum
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (α : ℝ) (p : ℕ) (X : Fin n → ES (dims 0)) (y : ES n) (k : Fin m) : ℝ :=
  let σ := polyLeakyReLU α p; let W₀ := rankOneWeights a b wBar
  ∑ i, y.ofLp i * upperScale p a b wBar k.succ *
    deriv (σ^[m - (k.succ).1]) (gammaBar p a b wBar k.succ *
      σ ⟪b k.succ, ffHiddenAct σ W₀ (X i) k.succ.castSucc.castSucc⟫_ℝ) *
    deriv σ ⟪b k.succ, ffHiddenAct σ W₀ (X i) k.succ.castSucc.castSucc⟫_ℝ *
    (lowerScale p a b wBar k.castSucc * σ^[k.1 + 1] ⟪b 0, X i⟫_ℝ)

private lemma hiddenColGradFactor_succ {α : ℝ} (p : ℕ) (hfac : HasRankOneFactorization α a b)
    (X : Fin n → ES (dims 0)) (y : ES n) (k : Fin m)
    (c₀ : Fin (dims k.succ.castSucc.castSucc)) :
    hiddenColGradFactor α p a b wBar X y k.succ c₀ =
      hiddenMidSum a b wBar α p X y k * ((a k.castSucc).ofLp c₀) ^ p := by
  simp only [hiddenColGradFactor_def, hiddenMidSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := congrArg (fun v ↦ v.ofLp c₀)
    (ffHiddenAct_rankOne (p := p) wBar hfac (X i) k.castSucc)
  simp only [PiLp.smul_apply, smul_eq_mul, vecPow_ofLp] at h1
  change _ * (ffHiddenAct (polyLeakyReLU α p) (rankOneWeights a b wBar) (X i)
    k.castSucc.castSucc.succ).ofLp c₀ = _
  rw [h1]; dsimp only [Fin.val_castSucc]; ring

private lemma aligned_of_abs_and_pow {d p : ℕ} (hp : 2 ≤ p) {D : ℝ} (hD : 0 < D)
    {u v : ES d} (hu_ne : ‖u‖ ≠ 0) (habs : ∀ r, |v.ofLp r| = |u.ofLp r| / D)
    (hpar : ∃ κ : ℝ, ∀ r, v.ofLp r = κ * (u.ofLp r) ^ p) :
    (∀ i j, u.ofLp i ≠ 0 → u.ofLp j ≠ 0 → |u.ofLp i| = |u.ofLp j|) ∧
      ∃ q : ℝ, (q = 1 ∨ q = -1) ∧ (VecNonneg u → v = (q / D) • u) ∧
        (Odd p → v = (q / D) • u) ∧ (Even p → v = (q / D) • vecAbs u) := by
  have ⟨r₀, hr₀⟩ : ∃ r₀ : Fin d, u.ofLp r₀ ≠ 0 := by
    by_contra! h; exact hu_ne (by rw [show u = 0 by ext r; exact h r, norm_zero])
  rcases hpar with ⟨κ, hκ⟩
  have hκ_abs : ∀ r, u.ofLp r ≠ 0 → |κ| * |u.ofLp r| ^ (p - 1) = 1 / D := fun r hr ↦
    mul_right_cancel₀ (abs_ne_zero.mpr hr) (by
      rw [mul_assoc, ← pow_succ, show p - 1 + 1 = p by omega, ← abs_pow, ← abs_mul, ← hκ r,
        habs r, one_div_mul_eq_div])
  have hκ_ne : |κ| ≠ 0 := fun h0 ↦
    (one_div_pos.mpr hD).ne' (by simpa [h0] using (hκ_abs r₀ hr₀).symm)
  refine ⟨fun i j hi hj ↦ (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (by omega : p - 1 ≠ 0)).mp
    (mul_left_cancel₀ hκ_ne ((hκ_abs i hi).trans (hκ_abs j hj).symm)), ?_⟩
  let q : ℝ := if 0 ≤ κ then 1 else -1
  have hq_mul : κ = q * |κ| := by
    simp only [q]; split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h0)]; ring
  have hcoord (t : Fin d → ℝ) (ht : ∀ r, u.ofLp r ≠ 0 → u.ofLp r ^ p = |u.ofLp r| ^ (p - 1) * t r)
      (ht0 : ∀ r, u.ofLp r = 0 → t r = 0) : v = (q / D) • WithLp.toLp 2 t := by
    ext r; simp only [PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (u.ofLp r) 0 with hr0 | hr
    · rw [hκ r, hr0, zero_pow (by omega), ht0 r hr0, mul_zero, mul_zero]
    · rw [hκ r, hq_mul, ht r hr, show q * |κ| * (|u.ofLp r| ^ (p - 1) * t r) =
        q * (|κ| * |u.ofLp r| ^ (p - 1)) * t r by ring, hκ_abs r hr]; ring
  have h_odd : Odd p → v = (q / D) • u := fun ⟨k, hk⟩ ↦ hcoord u.ofLp
    (fun r _ ↦ by rw [Even.pow_abs ⟨k, by omega⟩, ← pow_succ, show p - 1 + 1 = p by omega])
    fun _ h ↦ h
  have h_even : Even p → v = (q / D) • vecAbs u := fun hev ↦ hcoord (vecAbs u).ofLp
    (fun r _ ↦ by simp [← Even.pow_abs hev, ← pow_succ, show p - 1 + 1 = p by omega])
    fun _ h ↦ by simp [h]
  refine ⟨q, by simp only [q]; split_ifs <;> simp, fun hu_nn ↦ ?_, h_odd, h_even⟩
  exact Nat.even_or_odd p |>.elim
    (fun hev ↦ (h_even hev).trans (congrArg _ <| by
      ext r; simp [abs_of_nonneg (vecNonneg_iff.mp hu_nn r)]))
    h_odd

private def IsAlignedPair {d : ℕ} (p : ℕ) (D : ℝ) (u v : ES d) : Prop :=
  ∃ q : ℝ, (q = 1 ∨ q = -1) ∧ ((Odd p ∧ v = (q / D) • u) ∨ (Even p ∧ v = (q / D) • vecAbs u))

private lemma aligned_identities {d p : ℕ} (hp : 2 ≤ p) {D : ℝ} (hD : 0 < D) {u v : ES d}
    (hu_ne : ‖u‖ ≠ 0) (habs_eq : ∀ i j, u.ofLp i ≠ 0 → u.ofLp j ≠ 0 → |u.ofLp i| = |u.ofLp j|)
    (hal : IsAlignedPair p D u v) : ⟪v, vecPow p u⟫_ℝ ≠ 0 ∧
      (∃ sA : ℝ, ∀ r, v.ofLp r * (u.ofLp r) ^ (p - 1) = sA * u.ofLp r) ∧
      (∃ sB : ℝ, ∀ r, (u.ofLp r) ^ p = sB * v.ofLp r) := by
  have ⟨r₀, hr₀⟩ : ∃ r₀ : Fin d, u.ofLp r₀ ≠ 0 := by
    by_contra! h; exact hu_ne (by rw [show u = 0 by ext r; exact h r, norm_zero])
  let c : ℝ := |u.ofLp r₀|
  have hsum_pos : 0 < ∑ r : Fin d, |u.ofLp r| ^ (p + 1) := lt_of_lt_of_le
    (pow_pos (abs_pos.mpr hr₀) (p + 1)) (Finset.single_le_sum (f := fun r : Fin d ↦
      |u.ofLp r| ^ (p + 1)) (fun _ _ ↦ by positivity) (Finset.mem_univ r₀))
  rcases hal with ⟨q, hq, hbr⟩
  have hq_ne : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
  have hq_sq : q * q = 1 := by rcases hq with rfl | rfl <;> norm_num
  let t : Fin d → ℝ := fun r ↦ if Even p then |u.ofLp r| else u.ofLp r
  have hv_coord : ∀ r, v.ofLp r = (q / D) * t r := fun r ↦ by
    rcases hbr with ⟨hod, hv⟩ | ⟨hev, hv⟩ <;> simp [t, Nat.not_even_iff_odd, *]
  have ht_mul_pow : ∀ r, t r * (u.ofLp r) ^ p = |u.ofLp r| ^ (p + 1) := fun r ↦ by
    rcases hbr with ⟨⟨k, hk⟩, -⟩ | ⟨hev, -⟩
    · simp [t, Nat.not_even_iff_odd.mpr ⟨k, hk⟩, ← pow_succ',
        Even.pow_abs (⟨k + 1, by omega⟩ : Even (p + 1))]
    · simp only [t, hev, ↓reduceIte, ← Even.pow_abs hev (u.ofLp r), ← pow_succ']
  have h_ident (r : Fin d) (hr : u.ofLp r ≠ 0) :
      t r * (u.ofLp r) ^ (p - 1) = c ^ (p - 1) * u.ofLp r ∧
      (u.ofLp r) ^ p = c ^ (p - 1) * t r := by
    have hc_eq : |u.ofLp r| = c := habs_eq r r₀ hr hr₀
    rcases hbr with ⟨⟨k, hk⟩, -⟩ | ⟨hev, -⟩
    · have hpm1 : Even (p - 1) := ⟨k, by omega⟩
      have hp_eq : (u.ofLp r) ^ p = c ^ (p - 1) * u.ofLp r := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, ← Even.pow_abs hpm1, hc_eq]
      refine ⟨?_, by simpa [t, Nat.not_even_iff_odd.mpr ⟨k, hk⟩] using hp_eq⟩
      simp only [t, Nat.not_even_iff_odd.mpr ⟨k, hk⟩, ↓reduceIte, mul_comm (u.ofLp r)]
      rw [← Even.pow_abs hpm1 (u.ofLp r), hc_eq, mul_comm]
    · refine ⟨mul_left_cancel₀ hr ?_, ?_⟩
      · simp only [t, hev, ↓reduceIte]
        rw [show u.ofLp r * (|u.ofLp r| * (u.ofLp r) ^ (p - 1)) = |u.ofLp r| * (u.ofLp r) ^ p by
          rw [show (u.ofLp r) ^ p = u.ofLp r * (u.ofLp r) ^ (p - 1) by
            rw [← pow_succ', show p - 1 + 1 = p by omega]]; ring,
          ← Even.pow_abs hev, hc_eq, ← pow_succ', show p + 1 = (p - 1) + 2 by omega, pow_add,
          ← hc_eq, Even.pow_abs (by decide : Even 2)]; ring
      · simp only [t, hev, ↓reduceIte]; rw [← Even.pow_abs hev, hc_eq]
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  refine ⟨?_, ⟨q * c ^ (p - 1) / D, fun r ↦ ?_⟩, ⟨q * D * c ^ (p - 1), fun r ↦ ?_⟩⟩
  · have hin : ⟪v, vecPow p u⟫_ℝ = (q / D) * ∑ r, |u.ofLp r| ^ (p + 1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [star_trivial, vecPow_ofLp, hv_coord, mul_comm ((u.ofLp r) ^ p),
          mul_assoc (q / D), ht_mul_pow r]
    rw [hin]; exact mul_ne_zero (div_ne_zero hq_ne hD.ne') hsum_pos.ne'
  · rw [hv_coord]; rcases eq_or_ne (u.ofLp r) 0 with hr0 | hr
    · rw [hr0, zero_pow (by omega : p - 1 ≠ 0), mul_zero, mul_zero]
    · rw [mul_assoc, (h_ident r hr).1]; ring
  · rw [hv_coord]; rcases eq_or_ne (u.ofLp r) 0 with hr0 | hr
    · simp [t, hr0, zero_pow (by omega : p ≠ 0)]
    · rw [(h_ident r hr).2]; field_simp [hD.ne']; linear_combination c ^ (p - 1) * t r * hq_sq.symm

private lemma ha_ne_of_norm4 {p : ℕ} (hp : 2 ≤ p)
    (ha_norm : ∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2))
    (l : Fin (m + 1)) : ‖a l‖ ≠ 0 := fun h0 ↦ by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h4 : ‖a l‖ ^ 4 = 0 := by rw [h0]; norm_num
  rw [ha_norm l] at h4; exact (div_pos (pow_pos hp_pos _) (geomSum_pos (by omega))).ne' h4

private lemma kkt_rankOne_necessity (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (X : Fin n → ES (dims 0)) (y : ES n)
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖) (hfac : HasRankOneFactorization α a b)
    (hKKT : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU α p) X y)
      (rankOneWeights a b wBar)) :
    (∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2)) ∧
      ‖wBar‖ ^ 2 = 1 / geomSum p (m + 2) ∧
      (∀ l : Fin (m + 1), ∀ r, |(nextVec b wBar l).ofLp r| = |(a l).ofLp r| / alignDenom p m l) ∧
      (∀ l : Fin (m + 1), ∃ κ : ℝ, ∀ r, (nextVec b wBar l).ofLp r = κ * ((a l).ofLp r) ^ p) ∧
      IsNonzeroClarkeSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / geomSum p (m + 2)))
        (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0) := by
  let σ := polyLeakyReLU α p; let f := ffNCF σ X y; let W₀ := rankOneWeights a b wBar
  let hatP := geomSum p (m + 2); have hhat_pos : 0 < hatP := geomSum_pos (by omega)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [isNonzeroClarkeSphereKKTPoint_ffNCF_polyLeakyReLU_iff 1 α hp X y W₀,
    isNonzeroSphereKKTPoint_iff, isSphereKKTPoint_iff_gradient
      ((contDiff_ffNCF_polyLeakyReLU α hp X y).differentiable one_ne_zero W₀)] at hKKT
  rcases hKKT with ⟨⟨hW_norm, μ, hgrad⟩, hf_ne⟩
  have hlayer_frob : ∀ l₀ : Fin (m + 2),
      μ * (∑ r, ∑ c, (W₀.mat l₀ r c) ^ 2) = (p : ℝ) ^ (m + 1 - l₀.1) * f W₀ := fun l₀ ↦ by
    rw [← layer_euler_ffNCF α hp X y W₀ l₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by
      rw [hgrad, mat_smul, Matrix.smul_apply, smul_eq_mul]; ring
  have hμ_eq : μ = hatP * f W₀ := by
    have hsum := Finset.sum_congr rfl fun l₀ (_ : l₀ ∈ Finset.univ) ↦ hlayer_frob l₀
    rw [← Finset.mul_sum, ← FFWeights.norm_sq_eq, hW_norm, mul_one, ← Finset.sum_mul] at hsum
    exact hsum.trans (congrArg (· * f W₀) (by simpa [hatP] using geomSum_eq_sum_fin p (m + 2)))
  have hμ_ne : μ ≠ 0 := hμ_eq ▸ mul_ne_zero hhat_pos.ne' hf_ne
  have hfrob_eq : ∀ l₀ : Fin (m + 2),
      (∑ r, ∑ c, (W₀.mat l₀ r c) ^ 2) = (p : ℝ) ^ (m + 1 - l₀.1) / hatP := fun l₀ ↦
    mul_left_cancel₀ hf_ne (mul_left_cancel₀ hhat_pos.ne' (by
      rw [← mul_assoc, ← hμ_eq, hlayer_frob l₀, mul_comm (f W₀), ← mul_assoc,
        mul_div_cancel₀ _ hhat_pos.ne']))
  have ha_norm : ∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / hatP := fun l ↦ by
    have h1 := hfrob_eq l.castSucc; rw [frob_sq_rankOne_castSucc wBar, ← hnorm_eq l] at h1
    simpa only [Fin.val_castSucc] using (show ‖a l‖ ^ 4 = ‖a l‖ ^ 2 * ‖a l‖ ^ 2 by ring).trans h1
  have hw_norm : ‖wBar‖ ^ 2 = 1 / hatP := by
    have h1 := hfrob_eq (Fin.last (m + 1))
    rwa [frob_sq_rankOne_last wBar hOut, Fin.val_last, Nat.sub_self, pow_zero] at h1
  have habs_rel : ∀ l : Fin (m + 1), ∀ r,
      |(nextVec b wBar l).ofLp r| = |(a l).ofLp r| / alignDenom p m l := fun l r ↦ by
    have hbal := node_balance_ffNCF α hp X y W₀ hμ_ne hgrad l r r rfl
    rw [show (∑ c, (W₀.mat l.castSucc r c) ^ 2) = ((a l).ofLp r) ^ 2 * ‖b l‖ ^ 2 by
      rw [rankOneWeights_mat_castSucc, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [vecOuter_apply, mul_pow], ← hnorm_eq l] at hbal
    have hpow4 : |(a l).ofLp r| ^ 4 = (alignDenom p m l * |(nextVec b wBar l).ofLp r|) ^ 4 := by
      rw [Even.pow_abs (by decide : Even 4), mul_pow, Even.pow_abs (by decide : Even 4)]
      refine l.lastCases (motive := fun l' ↦ ∀ r' : Fin (dims l'.castSucc.succ),
          ((a l').ofLp r') ^ 2 * ‖a l'‖ ^ 2 =
            (p : ℝ) * ∑ r₂ : Fin (dims l'.succ.succ), (W₀.mat l'.succ r₂ r') ^ 2 →
          ((a l').ofLp r') ^ 4 = (alignDenom p m l') ^ 4 * ((nextVec b wBar l').ofLp r') ^ 4)
        (fun r' hb' ↦ ?_) (fun k r' hb' ↦ ?_) r hbal
      · have hcol : (∑ r₂ : Fin (dims (Fin.last m).succ.succ),
            (W₀.mat (Fin.last m).succ r₂ r') ^ 2) = (wBar.ofLp r') ^ 2 := by
          change (∑ r₂ : Fin (dims (Fin.last (m + 1)).succ),
            (W₀.mat (Fin.last (m + 1)) r₂ r') ^ 2) = _
          rw [fin_sum_unique_zero (by simpa using hOut) _, rankOneWeights_mat_last,
            Matrix.of_apply]
        have hsq := congrArg (· ^ 2) (hcol ▸ hb'); simp only [mul_pow, ← pow_mul] at hsq
        have han := ha_norm (Fin.last m)
        simp only [Fin.val_last, Nat.add_sub_self_left, pow_one] at han; rw [han] at hsq
        rw [show (alignDenom p m (Fin.last m)) ^ 4 = (p : ℝ) * hatP by
          simp only [alignDenom, ↓reduceIte]; exact rpow_one_fourth_pow_four (by positivity),
          nextVec_last]
        exact mul_left_cancel₀ hp_pos.ne' (by
          field_simp [hhat_pos.ne'] at hsq ⊢; linear_combination hsq)
      · have hcol : (∑ r₂ : Fin (dims k.castSucc.succ.succ),
            (W₀.mat k.castSucc.succ r₂ r') ^ 2) = ‖a k.succ‖ ^ 2 * ((b k.succ).ofLp r') ^ 2 := by
          change (∑ r₂ : Fin (dims k.succ.castSucc.succ), (W₀.mat k.succ.castSucc r₂ r') ^ 2) = _
          rw [rankOneWeights_mat_castSucc, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r₂ _ ↦ by simp [vecOuter_apply, mul_pow]
        have hsq := congrArg (· ^ 2) (hcol ▸ hb'); simp only [mul_pow, ← pow_mul] at hsq
        have han1 := ha_norm k.castSucc; have han2 := ha_norm k.succ
        rw [show m + 1 - k.castSucc.1 = (m + 1 - (k.succ).1) + 1 by
          simp only [Fin.val_castSucc, Fin.val_succ]; have := k.2; omega] at han1
        conv_rhs at han1 => rw [pow_succ', mul_div_assoc, ← han2]
        rw [han1] at hsq; have ha2_pos : 0 < ‖a k.succ‖ ^ 4 := by rw [han2]; positivity
        rw [alignDenom_castSucc, rpow_one_fourth_pow_four (by positivity), nextVec_castSucc]
        exact mul_left_cancel₀ (mul_pos hp_pos ha2_pos).ne' (by linear_combination hsq)
    rw [(pow_left_inj₀ (abs_nonneg _) (mul_nonneg (alignDenom_pos hp m l).le (abs_nonneg _))
      (by decide : 4 ≠ 0)).mp hpow4, mul_div_cancel_left₀ _ (alignDenom_pos hp m l).ne']
  have hsum_r_eq (l : Fin (m + 1)) (c₀ : Fin (dims l.castSucc.castSucc)) :
      (∑ r₂, (a l).ofLp r₂ * (gradient f W₀).mat l.castSucc r₂ c₀) =
        μ * ‖a l‖ ^ 2 * (b l).ofLp c₀ := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by
      rw [hgrad, mat_smul, Matrix.smul_apply, rankOneWeights_mat_castSucc, vecOuter_apply,
        smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
  have hpar : ∀ l : Fin (m + 1), ∃ κ : ℝ, ∀ c₀,
      (nextVec b wBar l).ofLp c₀ = κ * ((a l).ofLp c₀) ^ p :=
    Fin.lastCases (motive := fun l : Fin (m + 1) ↦
        ∃ κ : ℝ, ∀ c₀, (nextVec b wBar l).ofLp c₀ = κ * ((a l).ofLp c₀) ^ p)
      ⟨(lowerScale p a b wBar (Fin.last m) * reducedNCF σ (m + 1) X y (b 0)) / μ, fun c₀ ↦ by
        let r₀ : Fin (dims (Fin.last (m + 1)).succ) := ⟨0, by simp [hOut]⟩
        have hg1 := grad_ffNCF_last_mat hOut hp wBar hfac X y r₀ c₀
        rw [show (gradient f W₀).mat (Fin.last (m + 1)) r₀ c₀ = μ * wBar.ofLp c₀ by
          rw [hgrad, mat_smul, Matrix.smul_apply, rankOneWeights_mat_last, Matrix.of_apply,
            smul_eq_mul]] at hg1; rw [nextVec_last]
        exact mul_left_cancel₀ hμ_ne (by
          change μ * wBar.ofLp c₀ = _; rw [hg1]; field_simp [hμ_ne]; ring)⟩
      fun k ↦ by
        let S := ∑ r₂, (a k.succ).ofLp r₂ * ((nextVec b wBar k.succ).ofLp r₂ *
          ((a k.succ).ofLp r₂) ^ (p - 1)) * hiddenMidSum a b wBar α p X y k
        refine ⟨S / (μ * ‖a k.succ‖ ^ 2), fun c₀ ↦ ?_⟩; rw [nextVec_castSucc]
        have hsum_l : (∑ r₂, (a k.succ).ofLp r₂ * (gradient f W₀).mat k.succ.castSucc r₂ c₀) =
            S * ((a k.castSucc).ofLp c₀) ^ p := by
          simp only [S, Finset.sum_mul]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
          rw [grad_ffNCF_hidden_mat hOut hp wBar hfac X y k.succ r₂ c₀,
            hiddenColGradFactor_succ wBar p hfac X y k c₀]; ring
        have hden_ne := mul_ne_zero hμ_ne (pow_ne_zero 2 (ha_ne_of_norm4 hp ha_norm k.succ))
        exact mul_left_cancel₀ hden_ne
          (by rw [← hsum_r_eq k.succ c₀, hsum_l, ← mul_assoc, mul_div_cancel₀ _ hden_ne])
  refine ⟨ha_norm, hw_norm, habs_rel, hpar, ?_⟩
  let b0 : ES (dims 0) := b 0
  change IsNonzeroClarkeSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / hatP))
    (reducedNCF σ (m + 1) X y) b0
  rw [isNonzeroClarkeSphereKKTPoint_reducedNCF_polyLeakyReLU_iff _ α hp (m + 1) X y b0,
    isNonzeroSphereKKTPoint_iff, isSphereKKTPoint_iff_gradient
      ((contDiff_reducedNCF_polyLeakyReLU α hp (m + 1) X y).differentiable one_ne_zero b0)]
  have hfac_ncf := ffNCF_rankOne hOut (p := p) wBar hfac X y
  have htot_ne : totalScale p a b wBar ≠ 0 := fun h0 ↦ hf_ne (by
    change ffNCF (polyLeakyReLU α p) X y (rankOneWeights a b wBar) = 0
    rw [hfac_ncf, h0, zero_mul])
  have hred_ne : reducedNCF σ (m + 1) X y b0 ≠ 0 := fun h0 ↦ hf_ne (by
    change ffNCF (polyLeakyReLU α p) X y (rankOneWeights a b wBar) = 0
    rw [hfac_ncf]; exact mul_eq_zero_of_right _ h0)
  have hb0_norm : ‖b0‖ ^ 2 = Real.sqrt ((p : ℝ) ^ (m + 1) / hatP) := by
    have hb4 : (‖b0‖ ^ 2) ^ 2 = (p : ℝ) ^ (m + 1) / hatP := by
      rw [← pow_mul, show ‖b0‖ = ‖a 0‖ from (hnorm_eq 0).symm]
      simpa [Fin.val_zero, Nat.sub_zero] using ha_norm 0
    rw [← hb4, Real.sqrt_sq (sq_nonneg _)]
  refine ⟨⟨hb0_norm, (μ * ‖a 0‖ ^ 2) / totalScale p a b wBar, ?_⟩, hred_ne⟩
  ext c0'; let c₀ : Fin (dims (0 : Fin (m + 1)).castSucc.castSucc) := c0'
  have hsum_l : (∑ r₀, (a 0).ofLp r₀ * (gradient f W₀).mat (0 : Fin (m + 1)).castSucc r₀ c₀) =
      totalScale p a b wBar * (gradient (reducedNCF σ (m + 1) X y) b0).ofLp c0' := by
    rw [← gammaBar_zero_mul_layer0_sum wBar hp hfac X y c₀,
      show gammaBar p a b wBar 0 = ∑ r₀, ((a 0).ofLp r₀) ^ p * (nextVec b wBar 0).ofLp r₀ by
        rw [gammaBar_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun r₀ _ ↦ by rw [vecPow_ofLp, star_trivial],
      Finset.sum_mul]; refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [grad_ffNCF_hidden_mat hOut hp wBar hfac X y 0 r₀ c₀, ← mul_assoc ((a 0).ofLp r₀),
      ← mul_assoc ((a 0).ofLp r₀), mul_comm ((a 0).ofLp r₀) ((nextVec b wBar 0).ofLp r₀),
      mul_assoc ((nextVec b wBar 0).ofLp r₀),
      show (a 0).ofLp r₀ * ((a 0).ofLp r₀) ^ (p - 1) = ((a 0).ofLp r₀) ^ p by
        rw [← pow_succ', show p - 1 + 1 = p by omega], mul_comm ((nextVec b wBar 0).ofLp r₀)]
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ htot_ne
    (by rw [← hsum_l, hsum_r_eq 0 c₀, ← mul_assoc, mul_div_cancel₀ _ htot_ne])

private lemma kkt_rankOne_sufficiency (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (X : Fin n → ES (dims 0)) (y : ES n)
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖) (hfac : HasRankOneFactorization α a b)
    (ha_norm : ∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2))
    (hw_norm : ‖wBar‖ ^ 2 = 1 / geomSum p (m + 2))
    (habs_eq : ∀ l : Fin (m + 1), ∀ i j,
      (a l).ofLp i ≠ 0 → (a l).ofLp j ≠ 0 → |(a l).ofLp i| = |(a l).ofLp j|)
    (hal : ∀ l : Fin (m + 1), IsAlignedPair p (alignDenom p m l) (a l) (nextVec b wBar l))
    (hb0_kkt : IsNonzeroClarkeSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / geomSum p (m + 2)))
      (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0)) :
    IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU α p) X y) (rankOneWeights a b wBar) := by
  let σ := polyLeakyReLU α p; let f := ffNCF σ X y; let W₀ := rankOneWeights a b wBar
  let hatP := geomSum p (m + 2); let b0 : ES (dims 0) := b 0
  have hhat_pos : 0 < hatP := geomSum_pos (by omega)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hid := fun l ↦ aligned_identities hp (alignDenom_pos hp m l)
    (ha_ne_of_norm4 hp ha_norm l) (habs_eq l) (hal l)
  have hg_ne : ∀ l : Fin (m + 1), gammaBar p a b wBar l ≠ 0 := fun l ↦ by
    rw [gammaBar_def]; exact (hid l).1
  have hls_ne : ∀ l : Fin (m + 1), lowerScale p a b wBar l ≠ 0 :=
    Fin.induction (by rw [lowerScale_zero]; exact one_ne_zero) fun k ih ↦ by
      rw [lowerScale_succ]; exact pow_ne_zero p (mul_ne_zero ih (hg_ne k.castSucc))
  change IsNonzeroClarkeSphereKKTPoint _ (reducedNCF σ (m + 1) X y) b0 at hb0_kkt
  rw [isNonzeroClarkeSphereKKTPoint_reducedNCF_polyLeakyReLU_iff _ α hp (m + 1) X y b0,
    isNonzeroSphereKKTPoint_iff, isSphereKKTPoint_iff_gradient
      ((contDiff_reducedNCF_polyLeakyReLU α hp (m + 1) X y).differentiable one_ne_zero b0)]
    at hb0_kkt
  rcases hb0_kkt with ⟨⟨_, lam_red, hgrad_b0⟩, hred_ne⟩
  have hf_ne : f W₀ ≠ 0 := by
    rw [show f W₀ = totalScale p a b wBar * reducedNCF σ (m + 1) X y b0 from
      ffNCF_rankOne hOut (p := p) wBar hfac X y, totalScale_def]
    exact mul_ne_zero (mul_ne_zero (hls_ne (Fin.last m)) (hg_ne (Fin.last m))) hred_ne
  have hfrob : ∀ l₀ : Fin (m + 2),
      (∑ r, ∑ c, (W₀.mat l₀ r c) ^ 2) = (p : ℝ) ^ (m + 1 - l₀.1) / hatP := Fin.lastCases
    (by rw [frob_sq_rankOne_last wBar hOut, hw_norm]; simp [hatP])
    fun l ↦ by
      rw [frob_sq_rankOne_castSucc wBar, ← hnorm_eq l, ← pow_add]; simpa [hatP] using ha_norm l
  have hW_norm : ‖W₀‖ ^ 2 = 1 := by
    rw [FFWeights.norm_sq_eq]; simp_rw [hfrob, ← Finset.sum_div]
    rw [show (∑ x : Fin (m + 2), (p : ℝ) ^ (m + 1 - x.1)) = hatP from by
      simpa [Nat.add_sub_cancel] using geomSum_eq_sum_fin p (m + 2), div_self hhat_pos.ne']
  have hprop : ∀ l₀ : Fin (m + 2), ∃ αl : ℝ, ∀ r c,
      (gradient f W₀).mat l₀ r c = αl * W₀.mat l₀ r c := Fin.lastCases
    (by rcases (hid (Fin.last m)).2.2 with ⟨sB, hsB⟩
        exact ⟨(lowerScale p a b wBar (Fin.last m) * reducedNCF σ (m + 1) X y (b 0)) * sB,
          fun r₀ c₀ ↦ by
            rw [grad_ffNCF_last_mat hOut hp wBar hfac X y r₀ c₀, hsB c₀, nextVec_last,
              rankOneWeights_mat_last, Matrix.of_apply]; ring⟩)
    (Fin.cases
      (by rcases (hid 0).2.1 with ⟨sA, hsA⟩
          refine ⟨sA * (totalScale p a b wBar * lam_red / gammaBar p a b wBar 0), fun r₀ c₀ ↦ ?_⟩
          have hsum_eq := gammaBar_zero_mul_layer0_sum wBar hp hfac X y c₀
          have hc := congrArg (fun v ↦ v.ofLp c₀) hgrad_b0
          change (gradient (reducedNCF σ (m + 1) X y) (b 0)).ofLp c₀ = lam_red * (b 0).ofLp c₀
            at hc
          rw [hc] at hsum_eq
          have hS : hiddenColGradFactor α p a b wBar X y 0 c₀ =
              (totalScale p a b wBar * lam_red / gammaBar p a b wBar 0) * (b 0).ofLp c₀ :=
            mul_left_cancel₀ (hg_ne 0) (by rw [hsum_eq]; field_simp [(hg_ne 0)])
          rw [grad_ffNCF_hidden_mat hOut hp wBar hfac X y 0 r₀ c₀, hsA r₀, hS,
            rankOneWeights_mat_castSucc, vecOuter_apply]; ring)
      fun k ↦ by
        rcases (hid k.succ).2.1 with ⟨sA, hsA⟩; rcases (hid k.castSucc).2.2 with ⟨sB, hsB⟩
        exact ⟨sA * hiddenMidSum a b wBar α p X y k * sB, fun r₀ c₀ ↦ by
          rw [grad_ffNCF_hidden_mat hOut hp wBar hfac X y k.succ r₀ c₀, hsA r₀,
            hiddenColGradFactor_succ wBar p hfac X y k c₀, hsB c₀, nextVec_castSucc,
            rankOneWeights_mat_castSucc, vecOuter_apply]; ring⟩)
  rw [isNonzeroClarkeSphereKKTPoint_ffNCF_polyLeakyReLU_iff 1 α hp X y W₀,
    isNonzeroSphereKKTPoint_iff, isSphereKKTPoint_iff_gradient
      ((contDiff_ffNCF_polyLeakyReLU α hp X y).differentiable one_ne_zero W₀)]
  refine ⟨⟨hW_norm, hatP * f W₀, ?_⟩, hf_ne⟩
  ext l₀ r₀ c₀; rcases hprop l₀ with ⟨αl, hαl⟩
  have he := layer_euler_ffNCF α hp X y W₀ l₀
  rw [show (∑ r, ∑ c, (gradient f W₀).mat l₀ r c * W₀.mat l₀ r c) =
      αl * ((p : ℝ) ^ (m + 1 - l₀.1) / hatP) by
    rw [← hfrob l₀, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hαl r c]; ring] at he
  have hα_eq : αl = hatP * f W₀ := mul_right_cancel₀ (pow_pos hp_pos _).ne'
    (by field_simp [hhat_pos.ne'] at he ⊢; linear_combination he)
  change (gradient f W₀).mat l₀ r₀ c₀ = ((hatP * f W₀) • W₀).mat l₀ r₀ c₀
  rw [hαl r₀ c₀, hα_eq, mat_smul, Matrix.smul_apply, smul_eq_mul]

end RankOneKKT

/-! ### 2. Rank-One KKT Characterization for Polynomial Leaky ReLU (Theorem 4) -/

/-- Part (i) of the rank-one KKT characterization for polynomial Leaky ReLU
(`\label{L_layer_high_ncf}`, `main.tex` lines 311–316): assuming non-negative hidden factors
$\mathbf{a}_l \ge \mathbf{0}$ and $\mathbf{b}_{l+1} \ge \mathbf{0}$, $\overline{\mathbf{W}}_{1:L}$
is a non-zero KKT point of `ffNCF (polyLeakyReLU α p) X y` on the unit sphere if and only if the
layer norms, positive factor alignments, identical non-zero entries of $\mathbf{a}_l$, and reduced
sphere KKT condition for $\mathbf{b}_1$ hold (valid for every slope $\alpha \in \mathbb{R}$,
generalizing $\alpha \ne 1$). -/
theorem thm_poly_leaky_relu_kkt_ne_one {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) (α : ℝ) {p : ℕ} (hp : 2 ≤ p)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖)
    (ha_nn : ∀ l : Fin (m + 1), VecNonneg (a l)) (hb_nn : ∀ l : Fin m, VecNonneg (b l.succ)) :
    IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU α p) X y) (rankOneWeights a b wBar) ↔
      (∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2)) ∧
        ‖wBar‖ ^ 2 = 1 / geomSum p (m + 2) ∧
        (∀ l : Fin m, b l.succ = ((p : ℝ) ^ (1 / 4 : ℝ))⁻¹ • a l.castSucc) ∧
        (∃ q : ℝ, (q = 1 ∨ q = -1) ∧
          wBar = (q / ((p : ℝ) * geomSum p (m + 2)) ^ (1 / 4 : ℝ)) • a (Fin.last m)) ∧
        (∀ l : Fin (m + 1), ∀ i j,
          (a l).ofLp i ≠ 0 → (a l).ofLp j ≠ 0 → (a l).ofLp i = (a l).ofLp j) ∧
        IsNonzeroClarkeSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / geomSum p (m + 2)))
          (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0) := by
  have hfac : HasRankOneFactorization α a b :=
    (hasRankOneFactorization_iff α a b).mpr (Or.inr ⟨ha_nn, hb_nn⟩)
  constructor
  · intro hKKT
    rcases kkt_rankOne_necessity wBar hOut hp X y hnorm_eq hfac hKKT with
      ⟨ha_norm, hw_norm, habs, hpar, hb0_kkt⟩
    have hal := fun l ↦ aligned_of_abs_and_pow hp (alignDenom_pos hp m l)
      (ha_ne_of_norm4 hp ha_norm l) (habs l) (hpar l)
    refine ⟨ha_norm, hw_norm, fun k ↦ ?_, ?_, fun l i j hi hj ↦ ?_, hb0_kkt⟩
    · ext r; have hk := habs k.castSucc r
      rwa [nextVec_castSucc, alignDenom_castSucc,
        abs_of_nonneg (vecNonneg_iff.mp (hb_nn k) r),
        abs_of_nonneg (vecNonneg_iff.mp (ha_nn k.castSucc) r), div_eq_inv_mul] at hk
    · rcases (hal (Fin.last m)).2 with ⟨q, hq, hvec, -, -⟩
      exact ⟨q, hq, by simpa [nextVec_last, alignDenom] using hvec (ha_nn (Fin.last m))⟩
    · have heq := (hal l).1 i j hi hj
      rwa [abs_of_nonneg (vecNonneg_iff.mp (ha_nn l) i),
        abs_of_nonneg (vecNonneg_iff.mp (ha_nn l) j)] at heq
  · rintro ⟨ha_norm, hw_norm, hb_eq, ⟨q, hq, hw_eq⟩, ha_eq, hb0_kkt⟩
    have hvecAbs_a : ∀ l : Fin (m + 1), vecAbs (a l) = a l := fun l ↦ by
      ext r; simp [abs_of_nonneg (vecNonneg_iff.mp (ha_nn l) r)]
    refine kkt_rankOne_sufficiency wBar hOut hp X y hnorm_eq hfac ha_norm hw_norm
      (fun l i j hi hj ↦ by
        rw [abs_of_nonneg (vecNonneg_iff.mp (ha_nn l) i),
          abs_of_nonneg (vecNonneg_iff.mp (ha_nn l) j)]; exact ha_eq l i j hi hj)
      (Fin.lastCases (motive := fun l' ↦ IsAlignedPair p (alignDenom p m l') (a l')
          (nextVec b wBar l'))
        ⟨q, hq, Nat.even_or_odd p |>.elim
          (fun h ↦ Or.inr ⟨h, by simpa [nextVec_last, alignDenom, hvecAbs_a] using hw_eq⟩)
          (fun h ↦ Or.inl ⟨h, by simpa [nextVec_last, alignDenom] using hw_eq⟩)⟩
        (fun k ↦ ⟨1, Or.inl rfl, Nat.even_or_odd p |>.elim
          (fun h ↦ Or.inr ⟨h, by
            simp [nextVec_castSucc, alignDenom_castSucc, hvecAbs_a, one_div, hb_eq k]⟩)
          (fun h ↦ Or.inl ⟨h, by simp [nextVec_castSucc, alignDenom_castSucc, one_div, hb_eq k]⟩)⟩))
      hb0_kkt

/-- Smooth `IsNonzeroSphereKKTPoint` counterpart of `thm_poly_leaky_relu_kkt_ne_one`. -/
theorem thm_poly_leaky_relu_kkt_ne_one_smooth {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) (α : ℝ) {p : ℕ} (hp : 2 ≤ p)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖)
    (ha_nn : ∀ l : Fin (m + 1), VecNonneg (a l)) (hb_nn : ∀ l : Fin m, VecNonneg (b l.succ)) :
    IsNonzeroSphereKKTPoint 1 (ffNCF (polyLeakyReLU α p) X y) (rankOneWeights a b wBar) ↔
      (∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2)) ∧
        ‖wBar‖ ^ 2 = 1 / geomSum p (m + 2) ∧
        (∀ l : Fin m, b l.succ = ((p : ℝ) ^ (1 / 4 : ℝ))⁻¹ • a l.castSucc) ∧
        (∃ q : ℝ, (q = 1 ∨ q = -1) ∧
          wBar = (q / ((p : ℝ) * geomSum p (m + 2)) ^ (1 / 4 : ℝ)) • a (Fin.last m)) ∧
        (∀ l : Fin (m + 1), ∀ i j,
          (a l).ofLp i ≠ 0 → (a l).ofLp j ≠ 0 → (a l).ofLp i = (a l).ofLp j) ∧
        IsNonzeroSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / geomSum p (m + 2)))
          (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0) := by
  let b0 : ES (dims 0) := b 0
  rw [← isNonzeroClarkeSphereKKTPoint_ffNCF_polyLeakyReLU_iff 1 α hp X y _,
    thm_poly_leaky_relu_kkt_ne_one hOut α hp X y wBar hnorm_eq ha_nn hb_nn,
    show IsNonzeroClarkeSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / geomSum p (m + 2)))
        (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0) ↔ _ from
      isNonzeroClarkeSphereKKTPoint_reducedNCF_polyLeakyReLU_iff _ α hp (m + 1) X y b0]

/-- Part (ii) of the rank-one KKT characterization for polynomial Leaky ReLU when $\alpha = 1$
(`\label{L_layer_high_ncf}`, `main.tex` lines 318–323): without sign constraints on the hidden
factors, $\overline{\mathbf{W}}_{1:L}$ is a non-zero KKT point of `ffNCF (polyLeakyReLU α p) X y`
on the unit sphere if and only if the layer norms, parity-dependent signed factor alignments
(`Odd p` vs `Even p`), identical absolute values of non-zero entries of $\mathbf{a}_l$, and reduced
sphere KKT condition for $\mathbf{b}_1$ hold. -/
theorem thm_poly_leaky_relu_kkt_eq_one {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} (hα : α = 1) {p : ℕ} (hp : 2 ≤ p)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖) :
    IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU α p) X y) (rankOneWeights a b wBar) ↔
      (∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2)) ∧
        ‖wBar‖ ^ 2 = 1 / geomSum p (m + 2) ∧
        (Odd p →
          (∀ l : Fin m, ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
            b l.succ = (q / (p : ℝ) ^ (1 / 4 : ℝ)) • a l.castSucc) ∧
          (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
            wBar = (qL / ((p : ℝ) * geomSum p (m + 2)) ^ (1 / 4 : ℝ)) • a (Fin.last m))) ∧
        (Even p →
          (∀ l : Fin m, ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
            b l.succ = (q / (p : ℝ) ^ (1 / 4 : ℝ)) • vecAbs (a l.castSucc)) ∧
          (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
            wBar =
              (qL / ((p : ℝ) * geomSum p (m + 2)) ^ (1 / 4 : ℝ)) • vecAbs (a (Fin.last m)))) ∧
        (∀ l : Fin (m + 1), ∀ i j,
          (a l).ofLp i ≠ 0 → (a l).ofLp j ≠ 0 → |(a l).ofLp i| = |(a l).ofLp j|) ∧
        IsNonzeroClarkeSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / geomSum p (m + 2)))
          (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0) := by
  have hfac : HasRankOneFactorization α a b :=
    (hasRankOneFactorization_iff α a b).mpr (Or.inl hα)
  constructor
  · intro hKKT
    rcases kkt_rankOne_necessity wBar hOut hp X y hnorm_eq hfac hKKT with
      ⟨ha_norm, hw_norm, habs, hpar, hb0_kkt⟩
    have hal := fun l ↦ aligned_of_abs_and_pow hp (alignDenom_pos hp m l)
      (ha_ne_of_norm4 hp ha_norm l) (habs l) (hpar l)
    refine ⟨ha_norm, hw_norm, fun hp_od ↦ ⟨fun k ↦ ?_, ?_⟩, fun hp_ev ↦ ⟨fun k ↦ ?_, ?_⟩,
      fun l ↦ (hal l).1, hb0_kkt⟩
    · rcases (hal k.castSucc).2 with ⟨q, hq, -, hod, -⟩
      exact ⟨q, hq, by simpa [nextVec_castSucc, alignDenom_castSucc] using hod hp_od⟩
    · rcases (hal (Fin.last m)).2 with ⟨q, hq, -, hod, -⟩
      exact ⟨q, hq, by simpa [nextVec_last, alignDenom] using hod hp_od⟩
    · rcases (hal k.castSucc).2 with ⟨q, hq, -, -, hev⟩
      exact ⟨q, hq, by simpa [nextVec_castSucc, alignDenom_castSucc] using hev hp_ev⟩
    · rcases (hal (Fin.last m)).2 with ⟨q, hq, -, -, hev⟩
      exact ⟨q, hq, by simpa [nextVec_last, alignDenom] using hev hp_ev⟩
  · rintro ⟨ha_norm, hw_norm, hod_br, hev_br, habs_eq, hb0_kkt⟩
    refine kkt_rankOne_sufficiency wBar hOut hp X y hnorm_eq hfac ha_norm hw_norm habs_eq
      (fun l ↦ ?_) hb0_kkt
    rcases Nat.even_or_odd p with hp_ev | hp_od
    · rcases hev_br hp_ev with ⟨hb_ev, qL, hqL, hw_ev⟩
      exact Fin.lastCases (motive := fun l' ↦ IsAlignedPair p (alignDenom p m l') (a l')
          (nextVec b wBar l'))
        ⟨qL, hqL, Or.inr ⟨hp_ev, by simpa [nextVec_last, alignDenom] using hw_ev⟩⟩
        (fun k ↦ let ⟨q, hq, hbk⟩ := hb_ev k
          ⟨q, hq, Or.inr ⟨hp_ev, by simpa [nextVec_castSucc, alignDenom_castSucc] using hbk⟩⟩) l
    · rcases hod_br hp_od with ⟨hb_od, qL, hqL, hw_od⟩
      exact Fin.lastCases (motive := fun l' ↦ IsAlignedPair p (alignDenom p m l') (a l')
          (nextVec b wBar l'))
        ⟨qL, hqL, Or.inl ⟨hp_od, by simpa [nextVec_last, alignDenom] using hw_od⟩⟩
        (fun k ↦ let ⟨q, hq, hbk⟩ := hb_od k
          ⟨q, hq, Or.inl ⟨hp_od, by simpa [nextVec_castSucc, alignDenom_castSucc] using hbk⟩⟩) l

/-- Smooth `IsNonzeroSphereKKTPoint` counterpart of `thm_poly_leaky_relu_kkt_eq_one`. -/
theorem thm_poly_leaky_relu_kkt_eq_one_smooth {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} (hα : α = 1) {p : ℕ} (hp : 2 ≤ p)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖) :
    IsNonzeroSphereKKTPoint 1 (ffNCF (polyLeakyReLU α p) X y) (rankOneWeights a b wBar) ↔
      (∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2)) ∧
        ‖wBar‖ ^ 2 = 1 / geomSum p (m + 2) ∧
        (Odd p →
          (∀ l : Fin m, ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
            b l.succ = (q / (p : ℝ) ^ (1 / 4 : ℝ)) • a l.castSucc) ∧
          (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
            wBar = (qL / ((p : ℝ) * geomSum p (m + 2)) ^ (1 / 4 : ℝ)) • a (Fin.last m))) ∧
        (Even p →
          (∀ l : Fin m, ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
            b l.succ = (q / (p : ℝ) ^ (1 / 4 : ℝ)) • vecAbs (a l.castSucc)) ∧
          (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
            wBar =
              (qL / ((p : ℝ) * geomSum p (m + 2)) ^ (1 / 4 : ℝ)) • vecAbs (a (Fin.last m)))) ∧
        (∀ l : Fin (m + 1), ∀ i j,
          (a l).ofLp i ≠ 0 → (a l).ofLp j ≠ 0 → |(a l).ofLp i| = |(a l).ofLp j|) ∧
        IsNonzeroSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / geomSum p (m + 2)))
          (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0) := by
  let b0 : ES (dims 0) := b 0
  rw [← isNonzeroClarkeSphereKKTPoint_ffNCF_polyLeakyReLU_iff 1 α hp X y _,
    thm_poly_leaky_relu_kkt_eq_one hOut hα hp X y wBar hnorm_eq,
    show IsNonzeroClarkeSphereKKTPoint (Real.sqrt ((p : ℝ) ^ (m + 1) / geomSum p (m + 2)))
        (reducedNCF (polyLeakyReLU α p) (m + 1) X y) (b 0) ↔ _ from
      isNonzeroClarkeSphereKKTPoint_reducedNCF_polyLeakyReLU_iff _ α hp (m + 1) X y b0]

/-! ### 3. Concrete Multi-Dimensional Non-Vacuity Witness -/

/-- Concrete 3-layer (`m = 1`, `L = 3`, `dims = ![2, 2, 2, 1]`) Squared-ReLU (`α = 0, p = 2`)
rank-one weight configuration with 2-dimensional hidden layers and strictly positive hidden
entries jointly satisfying all hypotheses and conclusions of `thm_poly_leaky_relu_kkt_ne_one`. -/
theorem exists_nonvacuous_poly_leaky_relu_kkt :
    let dims : Fin (1 + 2 + 1) → ℕ := ![2, 2, 2, 1]
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin 1))
      (a : ∀ l : Fin 2, EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
      (b : ∀ l : Fin 2, EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
      (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last 1).castSucc.succ))),
      dims (Fin.last 3) = 1 ∧ (∀ l : Fin 2, ‖a l‖ = ‖b l‖) ∧
      (∀ l : Fin 2, ∀ r : Fin (dims l.castSucc.succ), 0 < (a l).ofLp r) ∧
      (∀ l : Fin 1, VecNonneg (b l.succ)) ∧
      IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU 0 2) X y) (rankOneWeights a b wBar) ∧
      IsNonzeroSphereKKTPoint 1 (ffNCF (polyLeakyReLU 0 2) X y) (rankOneWeights a b wBar) := by
  let dims : Fin (1 + 2 + 1) → ℕ := ![2, 2, 2, 1]
  have hgeom : geomSum 2 3 = 7 := by rw [geomSum_def]; norm_num [Finset.sum_range_succ]
  let X : Fin 1 → ES (dims 0) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
  let y : ES 1 := WithLp.toLp 2 fun _ ↦ 1
  let c0 : ℝ := (1 / 7 : ℝ) ^ (1 / 4 : ℝ); let c1 : ℝ := (1 / 14 : ℝ) ^ (1 / 4 : ℝ)
  have ⟨hc0_pos, hc1_pos⟩ : 0 < c0 ∧ 0 < c1 := ⟨by positivity, by positivity⟩
  have ⟨hc0_4, hc1_4⟩ : c0 ^ 4 = 1 / 7 ∧ c1 ^ 4 = 1 / 14 :=
    ⟨rpow_one_fourth_pow_four (by positivity), rpow_one_fourth_pow_four (by positivity)⟩
  let a : ∀ l : Fin 2, ES (dims l.castSucc.succ) :=
    Fin.cases (WithLp.toLp 2 fun _ ↦ c0) (fun _ ↦ WithLp.toLp 2 fun _ ↦ c1)
  let b : ∀ l : Fin 2, ES (dims l.castSucc.castSucc) :=
    Fin.cases (WithLp.toLp 2 fun _ ↦ c0)
      (fun _ ↦ ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ • WithLp.toLp 2 fun _ ↦ c0)
  let wBar : ES (dims (Fin.last 1).castSucc.succ) :=
    (1 / ((2 : ℝ) * geomSum 2 3) ^ (1 / 4 : ℝ)) • a (Fin.last 1)
  have hconst4 (c : ℝ) : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ c)‖ ^ 4 = 4 * c ^ 4 := by
    have h2 : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ c)‖ ^ 2 = 2 * c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [show ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ c)‖ ^ 4 =
      (‖WithLp.toLp 2 (fun _ : Fin 2 ↦ c)‖ ^ 2) ^ 2 by ring, h2]; ring
  have ha0_4 : ‖a 0‖ ^ 4 = 4 / 7 := by
    change ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ c0)‖ ^ 4 = _; rw [hconst4, hc0_4]; norm_num
  have ha1_4 : ‖a (Fin.succ 0)‖ ^ 4 = 2 / 7 := by
    change ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ c1)‖ ^ 4 = _; rw [hconst4, hc1_4]; norm_num
  have hb1_4 : ‖b (Fin.succ 0)‖ ^ 4 = 2 / 7 := by
    change ‖((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ • WithLp.toLp 2 (fun _ : Fin 2 ↦ c0)‖ ^ 4 = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      rpow_one_fourth_pow_four (by positivity), hconst4, hc0_4]; norm_num
  have hnorm_eq : ∀ l : Fin 2, ‖a l‖ = ‖b l‖ := Fin.cases rfl fun k ↦ by
    rcases Fin.eq_zero k with rfl
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 4 ≠ 0)).mp
      (ha1_4.trans hb1_4.symm)
  have ha_pos : ∀ l : Fin 2, ∀ r, 0 < (a l).ofLp r :=
    Fin.cases (fun _ ↦ hc0_pos) fun k _ ↦ by rcases Fin.eq_zero k with rfl; exact hc1_pos
  have ha_nn : ∀ l : Fin 2, VecNonneg (a l) := fun l ↦ vecNonneg_iff.mpr fun r ↦ (ha_pos l r).le
  have hb_nn : ∀ l : Fin 1, VecNonneg (b l.succ) := fun l ↦ by
    rcases Fin.eq_zero l with rfl
    exact vecNonneg_iff.mpr fun _ ↦ mul_nonneg (by positivity) hc0_pos.le
  have hw_norm : ‖wBar‖ ^ 2 = 1 / geomSum 2 3 := by
    refine (pow_left_inj₀ (sq_nonneg _) (by rw [hgeom]; positivity) (by decide : 2 ≠ 0)).mp ?_
    change (‖(1 / ((2 : ℝ) * geomSum 2 3) ^ (1 / 4 : ℝ)) • a (Fin.last 1)‖ ^ 2) ^ 2 = _
    rw [← pow_mul, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one
        (by rw [hgeom]; positivity)), mul_pow, div_pow, one_pow,
      rpow_one_fourth_pow_four (by rw [hgeom]; positivity), hgeom,
      show a (Fin.last 1) = a (Fin.succ 0) from rfl, ha1_4]; norm_num
  have hb0_kkt : IsNonzeroClarkeSphereKKTPoint (Real.sqrt ((2 : ℝ) ^ 2 / geomSum 2 3))
      (reducedNCF (polyLeakyReLU 0 2) 2 X y) (b 0) := by
    let b0 : ES (dims 0) := b 0; change IsNonzeroClarkeSphereKKTPoint _ _ b0
    rw [isNonzeroClarkeSphereKKTPoint_reducedNCF_polyLeakyReLU_iff _ 0 (by decide) 2 X y b0,
      isNonzeroSphereKKTPoint_iff, isSphereKKTPoint_iff_gradient
        ((contDiff_reducedNCF_polyLeakyReLU 0 (by decide) 2 X y).differentiable one_ne_zero b0)]
    have hin0 : ⟪X 0, b0⟫_ℝ = 2 * c0 := by
      change ⟪WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), WithLp.toLp 2 (fun _ : Fin 2 ↦ c0)⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; norm_num; ring
    refine ⟨⟨by rw [← Real.sqrt_sq (sq_nonneg _), ← pow_mul, show ‖b0‖ ^ 4 = ‖a 0‖ ^ 4 from rfl,
        ha0_4, hgeom]; norm_num,
      deriv ((polyLeakyReLU 0 2)^[2]) (2 * c0) / c0, by
        ext r; rw [grad_reducedNCF_ofLp (p := 2) 0 (by decide) 2 X y b0 r, Fin.sum_univ_one, hin0]
        simp [PiLp.smul_apply, smul_eq_mul, show y.ofLp 0 = 1 from rfl,
          show (X 0).ofLp r = 1 from rfl, show b0.ofLp r = c0 from rfl,
          div_mul_cancel₀ _ hc0_pos.ne']⟩, ?_⟩
    rw [reducedNCF_apply, Fin.sum_univ_one]
    change y.ofLp 0 * (polyLeakyReLU 0 2)^[2] ⟪X 0, b0⟫_ℝ ≠ 0
    rw [show y.ofLp 0 = 1 from rfl, one_mul, hin0, Function.iterate_succ_apply',
      Function.iterate_one]
    simp only [polyLeakyReLU_apply, zero_mul, max_eq_left (by positivity : (0 : ℝ) ≤ 2 * c0),
      max_eq_left (sq_nonneg (2 * c0))]
    positivity
  have hKKT := (thm_poly_leaky_relu_kkt_ne_one (dims := dims) rfl 0 (by decide) X y wBar
    hnorm_eq ha_nn hb_nn).mpr ⟨Fin.cases (by rw [ha0_4, hgeom]; norm_num)
      (fun k ↦ by rcases Fin.eq_zero k with rfl; rw [ha1_4, hgeom]; norm_num),
      hw_norm, fun l ↦ by rcases Fin.eq_zero l with rfl; rfl, ⟨1, Or.inl rfl, rfl⟩,
      Fin.cases (fun _ _ _ _ ↦ rfl)
        (fun k ↦ by rcases Fin.eq_zero k with rfl; exact fun _ _ _ _ ↦ rfl), hb0_kkt⟩
  exact ⟨X, y, a, b, wBar, rfl, hnorm_eq, ha_pos, hb_nn, hKKT,
    (isNonzeroClarkeSphereKKTPoint_ffNCF_polyLeakyReLU_iff 1 0 (by decide) X y _).mp hKKT⟩

end Papers.arxiv_2403_08121
