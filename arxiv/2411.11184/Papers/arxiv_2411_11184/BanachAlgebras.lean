module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Papers.arxiv_2411_11184.ExpAndDilation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
/-!
# Banach Algebras $\mathrm{Afr}_n^\xi$ and Fréchet Algebra $\mathrm{Afr}_n^\infty$
This module formalizes §2.1 of Yury A. Neretin, *A Lie group corresponding to the free Lie algebra
and its universality* (`arXiv:2411.11184`): the weighted $\ell^1$-normed Banach algebras
$\mathrm{Afr}_n^\xi$, the Fréchet algebra $\mathrm{Afr}_n^\infty = \bigcap_{\xi > 0}
\mathrm{Afr}_n^\xi$, the scaling maps $\mathcal{M}_t$ and anti-automorphism $x \mapsto x^\circ$,
the continuous universal extension to Banach algebras and operator algebras (Proposition 2.1,
`pr:map`), and joint continuity of $(t, x) \mapsto \mathcal{M}_t x$ (Lemma 2.2, `l:continuity`).
## Main declarations
- `Papers.arxiv_2411_11184.xiNorm`, `Papers.arxiv_2411_11184.AfrXiSet`,
  `Papers.arxiv_2411_11184.AfrXi`, `Papers.arxiv_2411_11184.AfrXi.toLp`:
  weighted $\ell^1$ Banach algebras $\mathrm{Afr}_n^\xi$ and isometric equivalence with $\ell^1$.
- `Papers.arxiv_2411_11184.AfrXi.toAfrComplete`, `Papers.arxiv_2411_11184.AfrXi.ofLe`,
  `Papers.arxiv_2411_11184.afrToXi`, `Papers.arxiv_2411_11184.homogPartXi`,
  `Papers.arxiv_2411_11184.hasSum_homogPartXi`, `Papers.arxiv_2411_11184.dilationXi`,
  `Papers.arxiv_2411_11184.dilationXiIso`, `Papers.arxiv_2411_11184.starCircXi`:
  structural maps, homogeneous convergence, scaling, and anti-automorphism on $\mathrm{Afr}_n^\xi$.
- `Papers.arxiv_2411_11184.AfrInfty`, `Papers.arxiv_2411_11184.afrInftySeminorm`,
  `Papers.arxiv_2411_11184.withSeminorms_afrInftySeminorm`,
  `Papers.arxiv_2411_11184.dilationInfty`, `Papers.arxiv_2411_11184.starCircInfty`:
  the Fréchet/Polish algebra $\mathrm{Afr}_n^\infty$.
- `Papers.arxiv_2411_11184.evalBanachXi`, `Papers.arxiv_2411_11184.evalBanachInfty`,
  `Papers.arxiv_2411_11184.proposition_2_1_a`, `Papers.arxiv_2411_11184.proposition_2_1_b`:
  Proposition 2.1 (`pr:map`).
- `Papers.arxiv_2411_11184.continuous_dilationXi_Icc`,
  `Papers.arxiv_2411_11184.continuous_dilationInfty`,
  `Papers.arxiv_2411_11184.continuous_dilationInfty_Icc`: Lemma 2.2 (`l:continuity`).
## Source correspondence
- §2.1 (`arXiv:2411.11184`, `main.tex:827-950`):
  `xiNorm`, `AfrXi`, `AfrInfty`, `dilationXi`, `dilationInfty`, `starCircXi`, `starCircInfty`,
  `evalBanachXi`, `evalBanachInfty`, `proposition_2_1_a`, `proposition_2_1_b`,
  `continuous_dilationXi_Icc`, `continuous_dilationInfty_Icc`.
## Formalization Notes
None.
-/
public section
noncomputable section
open scoped Topology ENNReal
namespace Papers.arxiv_2411_11184
@[instance_reducible]
private def decidableEqWordBA (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm
attribute [local instance] decidableEqWordBA
/-! ### Weighted $\ell^1$-norm $\|x\|_\xi$ and summability set -/
/-- The weighted $\ell^1$-norm $\|x\|_\xi = \sum_\alpha \xi^{|\alpha|} |c_\alpha|$ on
$\overline{\mathrm{Afr}}_n$. -/
def xiNorm {n : ℕ} (ξ : ℝ) (x : AfrComplete n) : ℝ :=
  ∑' α : Word n, ξ ^ wordLength α * |coeff α x|
/-- The subset of formal series $x \in \overline{\mathrm{Afr}}_n$ with $\|x\|_\xi < \infty$. -/
def AfrXiSet (n : ℕ) (ξ : ℝ) : Set (AfrComplete n) :=
  {x | Summable fun α : Word n ↦ ξ ^ wordLength α * |coeff α x|}
theorem xiNorm_nonneg {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) (x : AfrComplete n) : 0 ≤ xiNorm ξ x :=
  tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg hξ _) (abs_nonneg _)
/-- Identity $\|x\|_\xi = \|\mathcal{M}_\xi x\|_1$ (`main.tex:847`). -/
theorem xiNorm_eq_xiNorm_one_dilation {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) (x : AfrComplete n) :
    xiNorm ξ x = xiNorm 1 (dilation ξ x) := by
  simp only [xiNorm, one_pow, one_mul, coeff_dilation, abs_mul, abs_pow, abs_of_nonneg hξ]
theorem mem_AfrXiSet_iff_dilation_mem_one {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {x : AfrComplete n} :
    x ∈ AfrXiSet n ξ ↔ dilation ξ x ∈ AfrXiSet n 1 := by
  simp only [AfrXiSet, Set.mem_ofPred_eq, one_pow, one_mul, coeff_dilation, abs_mul, abs_pow,
    abs_of_nonneg hξ]
theorem zero_mem_AfrXiSet (n : ℕ) (ξ : ℝ) : (0 : AfrComplete n) ∈ AfrXiSet n ξ := by simp [AfrXiSet]
theorem one_mem_AfrXiSet (n : ℕ) (ξ : ℝ) : (1 : AfrComplete n) ∈ AfrXiSet n ξ :=
  summable_of_ne_finset_zero (s := {(1 : Word n)}) fun α hα ↦ by
    simp [coeff_one_of_ne (by simpa using hα)]
theorem xiNorm_one (n : ℕ) (ξ : ℝ) : xiNorm ξ (1 : AfrComplete n) = 1 := by
  rw [xiNorm, tsum_eq_single (1 : Word n)]; · simp
  · intro α hα; simp [coeff_one_of_ne hα]
theorem add_mem_AfrXiSet {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {x y : AfrComplete n}
    (hx : x ∈ AfrXiSet n ξ) (hy : y ∈ AfrXiSet n ξ) : x + y ∈ AfrXiSet n ξ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hξ _) (abs_nonneg _))
    (fun α ↦ ?_) (hx.add hy)
  rw [coeff_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hξ _)
theorem neg_mem_AfrXiSet {n : ℕ} {ξ : ℝ} {x : AfrComplete n}
    (hx : x ∈ AfrXiSet n ξ) : -x ∈ AfrXiSet n ξ := by simpa [AfrXiSet] using hx
theorem sub_mem_AfrXiSet {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {x y : AfrComplete n}
    (hx : x ∈ AfrXiSet n ξ) (hy : y ∈ AfrXiSet n ξ) : x - y ∈ AfrXiSet n ξ := by
  rw [sub_eq_add_neg]; exact add_mem_AfrXiSet hξ hx (neg_mem_AfrXiSet hy)
theorem smul_mem_AfrXiSet {n : ℕ} {ξ : ℝ} (r : ℝ) {x : AfrComplete n}
    (hx : x ∈ AfrXiSet n ξ) : r • x ∈ AfrXiSet n ξ := by
  have h : (fun α : Word n ↦ ξ ^ wordLength α * |coeff α (r • x)|) =
      fun α ↦ |r| * (ξ ^ wordLength α * |coeff α x|) := by
    funext α; rw [coeff_smul, abs_mul]; ring
  rw [AfrXiSet, Set.mem_ofPred_eq, h]; exact hx.mul_left |r|
theorem mem_AfrXiSet_of_le {n : ℕ} {ξ η : ℝ} (hξ : 0 ≤ ξ) (h : ξ ≤ η) {x : AfrComplete n}
    (hx : x ∈ AfrXiSet n η) : x ∈ AfrXiSet n ξ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hξ _) (abs_nonneg _))
    (fun _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hξ h _) (abs_nonneg _)) hx
theorem xiNorm_le_of_le {n : ℕ} {ξ η : ℝ} (hξ : 0 ≤ ξ) (h : ξ ≤ η) {x : AfrComplete n}
    (hx : x ∈ AfrXiSet n η) : xiNorm ξ x ≤ xiNorm η x :=
  (mem_AfrXiSet_of_le hξ h hx).tsum_le_tsum
    (fun _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hξ h _) (abs_nonneg _)) hx
private theorem mul_mem_and_xiNorm_mul_le_one {n : ℕ} {x y : AfrComplete n}
    (hx : x ∈ AfrXiSet n 1) (hy : y ∈ AfrXiSet n 1) :
    x * y ∈ AfrXiSet n 1 ∧ xiNorm 1 (x * y) ≤ xiNorm 1 x * xiNorm 1 y := by
  have hx' : Summable fun α : Word n ↦ |coeff α x| := by simpa [AfrXiSet] using hx
  have hy' : Summable fun β : Word n ↦ |coeff β y| := by simpa [AfrXiSet] using hy
  have hfin : ∀ s : Finset (Word n),
      ∑ α ∈ s, (1 : ℝ) ^ wordLength α * |coeff α (x * y)| ≤ xiNorm 1 x * xiNorm 1 y := by
    intro s
    let P : Finset (Word n × Word n) := s.biUnion Finset.mulAntidiagonal
    have hdisj : (s : Set (Word n)).PairwiseDisjoint Finset.mulAntidiagonal := by
      intro α _ β _ hαβ; rw [Function.onFun, Finset.disjoint_left]; intro p hpα hpβ
      exact hαβ ((Finset.mem_mulAntidiagonal.mp hpα).symm.trans (Finset.mem_mulAntidiagonal.mp hpβ))
    have hsub : P ⊆ (P.image Prod.fst) ×ˢ (P.image Prod.snd) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc ∑ α ∈ s, (1 : ℝ) ^ wordLength α * |coeff α (x * y)|
        = ∑ α ∈ s, |coeff α (x * y)| := by simp
      _ ≤ ∑ α ∈ s, ∑ p ∈ Finset.mulAntidiagonal α, |coeff p.1 x| * |coeff p.2 y| := by
          refine Finset.sum_le_sum fun α _ ↦ ?_; rw [coeff_mul]
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs
            (fun p : Word n × Word n ↦ coeff p.1 x * coeff p.2 y) (Finset.mulAntidiagonal α)
      _ = ∑ p ∈ P, |coeff p.1 x| * |coeff p.2 y| := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ p ∈ (P.image Prod.fst) ×ˢ (P.image Prod.snd), |coeff p.1 x| * |coeff p.2 y| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (∑ α ∈ P.image Prod.fst, |coeff α x|) * (∑ β ∈ P.image Prod.snd, |coeff β y|) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ xiNorm 1 x * xiNorm 1 y :=
          mul_le_mul
            (by simpa [xiNorm] using hx'.sum_le_tsum (P.image Prod.fst) fun _ _ ↦ abs_nonneg _)
            (by simpa [xiNorm] using hy'.sum_le_tsum (P.image Prod.snd) fun _ _ ↦ abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (xiNorm_nonneg zero_le_one x)
  have hmem : x * y ∈ AfrXiSet n 1 := summable_of_sum_le (fun _ ↦ by positivity) hfin
  exact ⟨hmem, hmem.tsum_le_of_sum_le hfin⟩
theorem mul_mem_AfrXiSet {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {x y : AfrComplete n}
    (hx : x ∈ AfrXiSet n ξ) (hy : y ∈ AfrXiSet n ξ) : x * y ∈ AfrXiSet n ξ := by
  rw [mem_AfrXiSet_iff_dilation_mem_one hξ, map_mul]
  exact (mul_mem_and_xiNorm_mul_le_one ((mem_AfrXiSet_iff_dilation_mem_one hξ).mp hx)
    ((mem_AfrXiSet_iff_dilation_mem_one hξ).mp hy)).1
/-- Submultiplicativity $\|xy\|_\xi \le \|x\|_\xi \|y\|_\xi$ (`main.tex:841-848`). -/
theorem xiNorm_mul_le {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {x y : AfrComplete n}
    (hx : x ∈ AfrXiSet n ξ) (hy : y ∈ AfrXiSet n ξ) :
    xiNorm ξ (x * y) ≤ xiNorm ξ x * xiNorm ξ y := by
  rw [xiNorm_eq_xiNorm_one_dilation hξ, xiNorm_eq_xiNorm_one_dilation hξ,
    xiNorm_eq_xiNorm_one_dilation hξ, map_mul]
  exact (mul_mem_and_xiNorm_mul_le_one ((mem_AfrXiSet_iff_dilation_mem_one hξ).mp hx)
    ((mem_AfrXiSet_iff_dilation_mem_one hξ).mp hy)).2

/-! ### The Banach algebra $\mathrm{Afr}_n^\xi$ -/

/-- The Banach algebra $\mathrm{Afr}_n^\xi$ of formal associative series $x \in
\overline{\mathrm{Afr}}_n$ with $\|x\|_\xi < \infty$. -/
@[ext]
structure AfrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : Type where
  /-- The underlying formal associative series. -/
  val : AfrComplete n
  /-- Summability of the weighted $\ell^1$-norm series. -/
  summable : val ∈ AfrXiSet n ξ

namespace AfrXi

variable {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ}

/-- The canonical equivalence between `AfrXi n ξ hξ` and the weighted $\ell^1$ sequence space
`lp (fun _ : Word n ↦ ℝ) 1`. -/
def toLpEquiv (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : AfrXi n ξ hξ ≃ lp (fun _ : Word n ↦ ℝ) 1 where
  toFun x := ⟨fun α ↦ ξ ^ wordLength α * coeff α x.val, by
    change Memℓp (fun α : Word n ↦ ξ ^ wordLength α * coeff α x.val) 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simpa [AfrXiSet, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hξ] using x.summable⟩
  invFun f := ⟨ofCoeff n fun α ↦ (ξ ^ wordLength α)⁻¹ * f α, by
    have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simpa [AfrXiSet, coeff_ofCoeff, abs_mul, abs_inv, abs_pow, abs_of_pos hξ,
      mul_inv_cancel_left₀ (pow_ne_zero _ hξ.ne'), Real.norm_eq_abs] using hf⟩
  left_inv x := by ext α; simp [coeff_ofCoeff, inv_mul_cancel_left₀ (pow_ne_zero _ hξ.ne')]
  right_inv f := by ext α; simp [coeff_ofCoeff, mul_inv_cancel_left₀ (pow_ne_zero _ hξ.ne')]
theorem norm_toLpEquiv (x : AfrXi n ξ hξ) : ‖toLpEquiv n ξ hξ x‖ = xiNorm ξ x.val := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp_rw [show ∀ α : Word n, ‖(toLpEquiv n ξ hξ x) α‖ ^ (1 : ℝ≥0∞).toReal =
    ξ ^ wordLength α * |coeff α x.val| from fun α ↦ by
      simp [toLpEquiv, Real.norm_eq_abs, abs_of_pos hξ],
    ENNReal.toReal_one, div_one, Real.rpow_one]; rfl
theorem dist_toLpEquiv (x y : AfrXi n ξ hξ) :
    dist (toLpEquiv n ξ hξ x) (toLpEquiv n ξ hξ y) = xiNorm ξ (-x.val + y.val) := by
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  have hfun : ∀ α : Word n, ‖(toLpEquiv n ξ hξ x - toLpEquiv n ξ hξ y) α‖ ^ (1 : ℝ≥0∞).toReal =
      ξ ^ wordLength α * |coeff α (-x.val + y.val)| := fun α ↦ by
    simp only [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply, toLpEquiv,
      Equiv.coe_fn_mk, coeff_add, coeff_neg, Real.norm_eq_abs]
    rw [← mul_sub, abs_mul, abs_pow, abs_of_pos hξ, abs_sub_comm, sub_eq_neg_add]
  simp_rw [hfun, ENNReal.toReal_one, div_one, Real.rpow_one]; rfl
instance instZero : Zero (AfrXi n ξ hξ) := ⟨⟨0, zero_mem_AfrXiSet n ξ⟩⟩
instance instOne : One (AfrXi n ξ hξ) := ⟨⟨1, one_mem_AfrXiSet n ξ⟩⟩
instance instAdd : Add (AfrXi n ξ hξ) :=
  ⟨fun x y ↦ ⟨x.val + y.val, add_mem_AfrXiSet hξ.le x.summable y.summable⟩⟩
instance instNeg : Neg (AfrXi n ξ hξ) := ⟨fun x ↦ ⟨-x.val, neg_mem_AfrXiSet x.summable⟩⟩
instance instSub : Sub (AfrXi n ξ hξ) :=
  ⟨fun x y ↦ ⟨x.val - y.val, sub_mem_AfrXiSet hξ.le x.summable y.summable⟩⟩
instance instMul : Mul (AfrXi n ξ hξ) :=
  ⟨fun x y ↦ ⟨x.val * y.val, mul_mem_AfrXiSet hξ.le x.summable y.summable⟩⟩
instance instSMul : SMul ℝ (AfrXi n ξ hξ) :=
  ⟨fun r x ↦ ⟨r • x.val, smul_mem_AfrXiSet r x.summable⟩⟩
instance instNorm : Norm (AfrXi n ξ hξ) := ⟨fun x ↦ xiNorm ξ x.val⟩
@[simp] theorem val_zero : (0 : AfrXi n ξ hξ).val = 0 := rfl
@[simp] theorem val_one : (1 : AfrXi n ξ hξ).val = 1 := rfl
@[simp] theorem val_add (x y : AfrXi n ξ hξ) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : AfrXi n ξ hξ) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : AfrXi n ξ hξ) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_mul (x y : AfrXi n ξ hξ) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_smul (r : ℝ) (x : AfrXi n ξ hξ) : (r • x).val = r • x.val := rfl
theorem norm_def (x : AfrXi n ξ hξ) : ‖x‖ = xiNorm ξ x.val := rfl
instance instMetricSpace : MetricSpace (AfrXi n ξ hξ) :=
  (MetricSpace.induced (toLpEquiv n ξ hξ) (toLpEquiv n ξ hξ).injective inferInstance).replaceDist
    (fun x y ↦ xiNorm ξ (-x.val + y.val)) (funext₂ fun x y ↦ (dist_toLpEquiv x y).symm)
instance instNormedRing : NormedRing (AfrXi n ξ hξ) where
  add_assoc a b c := AfrXi.ext (add_assoc a.val b.val c.val)
  zero_add a := AfrXi.ext (zero_add a.val); add_zero a := AfrXi.ext (add_zero a.val)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := AfrXi.ext (neg_add_cancel a.val)
  add_comm a b := AfrXi.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := AfrXi.ext (sub_eq_add_neg a.val b.val)
  left_distrib a b c := AfrXi.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := AfrXi.ext (right_distrib a.val b.val c.val)
  zero_mul a := AfrXi.ext (zero_mul a.val); mul_zero a := AfrXi.ext (mul_zero a.val)
  mul_assoc a b c := AfrXi.ext (mul_assoc a.val b.val c.val)
  one_mul a := AfrXi.ext (one_mul a.val); mul_one a := AfrXi.ext (mul_one a.val)
  natCast k := ⟨(k : AfrComplete n), by
    simpa [← Algebra.algebraMap_eq_smul_one, map_natCast] using
      smul_mem_AfrXiSet (k : ℝ) (one_mem_AfrXiSet n ξ)⟩
  natCast_zero := AfrXi.ext Nat.cast_zero; natCast_succ k := AfrXi.ext (Nat.cast_succ k)
  intCast k := ⟨(k : AfrComplete n), by
    simpa [← Algebra.algebraMap_eq_smul_one, map_intCast] using
      smul_mem_AfrXiSet (k : ℝ) (one_mem_AfrXiSet n ξ)⟩
  intCast_ofNat k := AfrXi.ext (Int.cast_natCast k)
  intCast_negSucc k := AfrXi.ext (Int.cast_negSucc k)
  dist_eq _ _ := rfl; norm_mul_le x y := xiNorm_mul_le hξ.le x.summable y.summable
instance instNormedAlgebra : NormedAlgebra ℝ (AfrXi n ξ hξ) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : AfrXi n ξ hξ)
      map_one' := AfrXi.ext (one_smul ℝ (1 : AfrComplete n))
      map_mul' := fun r s ↦ AfrXi.ext (by
        change (r * s) • (1 : AfrComplete n) = (r • (1 : AfrComplete n)) * (s • (1 : AfrComplete n))
        rw [smul_mul_smul_comm, mul_one])
      map_zero' := AfrXi.ext (zero_smul ℝ (1 : AfrComplete n))
      map_add' := fun r s ↦ AfrXi.ext (add_smul r s (1 : AfrComplete n)) }
  commutes' r x := AfrXi.ext (by simp [val_mul, val_smul])
  smul_def' r x := AfrXi.ext (by simp [val_mul, val_smul])
  norm_smul_le r x := by
    rw [norm_def, norm_def, val_smul, xiNorm, xiNorm, ← tsum_mul_left, Real.norm_eq_abs]
    refine le_of_eq (tsum_congr fun α ↦ ?_); rw [coeff_smul, abs_mul]; ring
@[simp] theorem val_algebraMap (r : ℝ) :
    (algebraMap ℝ (AfrXi n ξ hξ) r).val = algebraMap ℝ (AfrComplete n) r := by
  change (r • (1 : AfrXi n ξ hξ)).val = _; rw [val_smul, val_one, Algebra.algebraMap_eq_smul_one]
@[simp] theorem val_pow (x : AfrXi n ξ hξ) (m : ℕ) : (x ^ m).val = x.val ^ m := by
  induction m with | zero => simp | succ m ih => rw [pow_succ, pow_succ, val_mul, ih]
@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → AfrXi n ξ hξ) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
instance instNontrivial : Nontrivial (AfrXi n ξ hξ) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg AfrXi.val h)⟩⟩
instance instLieRing : LieRing (AfrXi n ξ hξ) := LieRing.ofAssociativeRing
instance instLieAlgebra : LieAlgebra ℝ (AfrXi n ξ hξ) := LieAlgebra.ofAssociativeAlgebra
@[simp] theorem val_lie (x y : AfrXi n ξ hξ) : (⁅x, y⁆ : AfrXi n ξ hξ).val = ⁅x.val, y.val⁆ := rfl
/-- Isometric linear equivalence $\mathrm{Afr}_n^\xi \simeq_{\mathrm{li}} \ell^1(\mathcal{A},
\mathbb{R})$. -/
def toLp (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : AfrXi n ξ hξ ≃ₗᵢ[ℝ] lp (fun _ : Word n ↦ ℝ) 1 where
  toEquiv := toLpEquiv n ξ hξ
  map_add' x y := by ext α; simp [toLpEquiv, mul_add]; rfl
  map_smul' r x := by
    ext α; change ξ ^ wordLength α * coeff α (r • x).val = r * (ξ ^ wordLength α * coeff α x.val)
    rw [val_smul, coeff_smul]; ring
  norm_map' x := norm_toLpEquiv x
instance instCompleteSpace : CompleteSpace (AfrXi n ξ hξ) :=
  (completeSpace_congr (toLp n ξ hξ).isometry.isUniformEmbedding).mpr inferInstance
instance instNormOneClass : NormOneClass (AfrXi n ξ hξ) where
  norm_one := by rw [norm_def, val_one, xiNorm_one]
/-- Norm estimate for the commutator: $\|[x, y]\|_\xi \le 2 \|x\|_\xi \|y\|_\xi$
(`main.tex:842`). -/
theorem norm_lie_le (x y : AfrXi n ξ hξ) : ‖⁅x, y⁆‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  change ‖x * y - y * x‖ ≤ 2 * ‖x‖ * ‖y‖
  calc ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖x‖ * ‖y‖ := by ring
@[continuity, fun_prop]
theorem continuous_lie (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    Continuous (fun p : AfrXi n ξ hξ × AfrXi n ξ hξ ↦ ⁅p.1, p.2⁆) := by
  change Continuous (fun p : AfrXi n ξ hξ × AfrXi n ξ hξ ↦ p.1 * p.2 - p.2 * p.1); fun_prop
/-- Canonical continuous injective algebra homomorphism $\mathrm{Afr}_n^\xi \hookrightarrow
\overline{\mathrm{Afr}}_n$. -/
def toAfrComplete (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : AfrXi n ξ hξ →ₐ[ℝ] AfrComplete n where
  toFun x := x.val
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' _ := val_algebraMap _
@[simp] theorem toAfrComplete_apply (x : AfrXi n ξ hξ) : toAfrComplete n ξ hξ x = x.val := by rfl
theorem toAfrComplete_injective (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    Function.Injective (toAfrComplete n ξ hξ) := fun _ _ h ↦ AfrXi.ext h
theorem abs_coeff_le_div_norm (x : AfrXi n ξ hξ) (α : Word n) :
    |coeff α x.val| ≤ ‖x‖ / ξ ^ wordLength α := by
  rw [le_div_iff₀ (pow_pos hξ _), mul_comm]
  exact x.summable.le_tsum α fun _ _ ↦ mul_nonneg (pow_nonneg hξ.le _) (abs_nonneg _)
@[continuity, fun_prop]
theorem continuous_toAfrComplete (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    Continuous (toAfrComplete n ξ hξ) := by
  rw [continuous_iff_forall_coeff]; intro α
  let L : AfrXi n ξ hξ →ₗ[ℝ] ℝ := (coeff α).comp (toAfrComplete n ξ hξ).toLinearMap
  exact (L.mkContinuous (ξ ^ wordLength α)⁻¹ fun x ↦ by
    change |coeff α x.val| ≤ (ξ ^ wordLength α)⁻¹ * ‖x‖
    simpa [div_eq_inv_mul] using abs_coeff_le_div_norm x α).continuous
/-- Canonical contractive inclusion $\mathrm{Afr}_n^\eta \hookrightarrow \mathrm{Afr}_n^\xi$ for
$\xi \le \eta$. -/
def ofLe {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (h : ξ ≤ η) :
    AfrXi n η hη →ₐ[ℝ] AfrXi n ξ hξ where
  toFun x := ⟨x.val, mem_AfrXiSet_of_le hξ.le h x.summable⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' _ := AfrXi.ext (by simp)
theorem ofLe_injective {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (h : ξ ≤ η) :
    Function.Injective (ofLe (n := n) hξ hη h) :=
  fun _ _ hxy ↦ AfrXi.ext (congrArg (AfrXi.val : AfrXi n ξ hξ → AfrComplete n) hxy)
theorem norm_ofLe_le {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (h : ξ ≤ η) (x : AfrXi n η hη) :
    ‖ofLe hξ hη h x‖ ≤ ‖x‖ := xiNorm_le_of_le hξ.le h x.summable
@[continuity, fun_prop]
theorem continuous_ofLe {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (h : ξ ≤ η) :
    Continuous (ofLe (n := n) hξ hη h) :=
  ((ofLe (n := n) hξ hη h).toLinearMap.mkContinuous 1 fun x ↦ by
    simpa using norm_ofLe_le hξ hη h x).continuous

end AfrXi

/-! ### Monomials, generators, homogeneous decomposition, and separability -/

/-- The monomial $c \omega^\alpha \in \mathrm{Afr}_n^\xi$. -/
def monomialXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) (α : Word n) (c : ℝ) : AfrXi n ξ hξ :=
  ⟨monomial α c, summable_of_ne_finset_zero (s := {α}) fun β hβ ↦ by
    simp [coeff_monomial_of_ne (by simpa using hβ)]⟩
@[simp] theorem val_monomialXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (α : Word n) (c : ℝ) :
    (monomialXi n ξ hξ α c).val = monomial α c := by rfl
theorem norm_monomialXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (α : Word n) (c : ℝ) :
    ‖monomialXi n ξ hξ α c‖ = ξ ^ wordLength α * |c| := by
  rw [AfrXi.norm_def, xiNorm, tsum_eq_single α]; · simp
  · intro β hβ; simp [coeff_monomial_of_ne hβ]
/-- The $j$-th canonical generator $\omega_j \in \mathrm{Afr}_n^\xi$. -/
def omegaXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) (j : Fin n) : AfrXi n ξ hξ :=
  monomialXi n ξ hξ (FreeMonoid.of j) 1
@[simp] theorem val_omegaXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (j : Fin n) :
    (omegaXi n ξ hξ j).val = omega n j := by
  ext α; rw [omegaXi, val_monomialXi, coeff_monomial_eq_ite, coeff_omega_eq_ite]
theorem norm_omegaXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (j : Fin n) :
    ‖omegaXi n ξ hξ j‖ = ξ := by simp [omegaXi, norm_monomialXi]
/-- Canonical $\mathbb{R}$-algebra embedding $\mathrm{Afr}_n \hookrightarrow
\mathrm{Afr}_n^\xi$. -/
def afrToXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : Afr n →ₐ[ℝ] AfrXi n ξ hξ :=
  FreeAlgebra.lift ℝ (omegaXi n ξ hξ)
@[simp] theorem afrToXi_omegaAfr {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (j : Fin n) :
    afrToXi n ξ hξ (omegaAfr n j) = omegaXi n ξ hξ j := by simp [afrToXi, omegaAfr_def]
@[simp] theorem val_afrToXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (x : Afr n) :
    (afrToXi n ξ hξ x).val = afrToComplete n x := by
  have halg : (AfrXi.toAfrComplete n ξ hξ).comp (afrToXi n ξ hξ) = afrToComplete n := by
    apply FreeAlgebra.hom_ext; ext j
    simp only [Function.comp_apply, AlgHom.comp_apply, ← omegaAfr_def, afrToXi_omegaAfr,
      AfrXi.toAfrComplete_apply, val_omegaXi, afrToComplete_omegaAfr]
  exact DFunLike.congr_fun halg x
theorem afrToXi_injective (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    Function.Injective (afrToXi n ξ hξ) := fun _ _ hxy ↦
  afrToComplete_injective n (by simpa only [val_afrToXi] using congrArg AfrXi.val hxy)
/-- Homogeneous projection $x \mapsto x^{[j]}$ on $\mathrm{Afr}_n^\xi$. -/
def homogPartXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (j : ℕ) : AfrXi n ξ hξ →ₗ[ℝ] AfrXi n ξ hξ where
  toFun x := ⟨homogPart j x.val,
    summable_of_ne_finset_zero (s := finiteWordsOfLength n j) fun α hα ↦ by
      simp [coeff_homogPart_of_ne (by simpa [mem_finiteWordsOfLength] using hα)]⟩
  map_add' x y := AfrXi.ext (map_add (homogPart j) x.val y.val)
  map_smul' r x := AfrXi.ext (map_smul (homogPart j) r x.val)
@[simp] theorem val_homogPartXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (j : ℕ) (x : AfrXi n ξ hξ) :
    (homogPartXi j x).val = homogPart j x.val := by rfl
theorem homogPartXi_eq_sum {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (j : ℕ) (x : AfrXi n ξ hξ) :
    homogPartXi j x = ∑ α ∈ finiteWordsOfLength n j, monomialXi n ξ hξ α (coeff α x.val) := by
  apply AfrXi.ext; ext β
  rw [val_homogPartXi, coeff_homogPart, AfrXi.val_sum, map_sum]
  simp_rw [val_monomialXi, coeff_monomial_eq_ite]
  split_ifs with hβ
  · rw [Finset.sum_eq_single β]; · simp
    · intro α _ hαβ; exact ite_eq_right (Ne.symm hαβ)
    · intro hnot; exact (hnot (mem_finiteWordsOfLength.mpr hβ)).elim
  · symm; exact Finset.sum_eq_zero fun α hα ↦ ite_eq_right
      (by rintro rfl; exact hβ (mem_finiteWordsOfLength.mp hα))
/-- Unconditional norm convergence $x = \sum_\alpha c_\alpha \omega^\alpha$ in
$\mathrm{Afr}_n^\xi$. -/
theorem hasSum_monomialXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (x : AfrXi n ξ hξ) :
    HasSum (fun α : Word n ↦ monomialXi n ξ hξ α (coeff α x.val)) x := by
  let term : Word n → ℝ := fun α ↦ ξ ^ wordLength α * |coeff α x.val|
  rw [HasSum, Metric.tendsto_nhds]; intro ε hε
  have hs := Metric.tendsto_nhds.mp x.summable.hasSum ε hε
  filter_upwards [hs] with s hs_lt
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (x.summable.sum_le_tsum s fun _ _ ↦ mul_nonneg (pow_nonneg hξ.le _) (abs_nonneg _))),
    neg_sub] at hs_lt
  suffices hdiff : dist (∑ α ∈ s, monomialXi n ξ hξ α (coeff α x.val)) x =
      (∑' α, term α) - ∑ α ∈ s, term α by rw [hdiff]; exact hs_lt
  rw [dist_comm, dist_eq_norm, AfrXi.norm_def, xiNorm]
  have hcoeff : ∀ α,
      ξ ^ wordLength α * |coeff α (x - ∑ β ∈ s, monomialXi n ξ hξ β (coeff β x.val)).val| =
        if α ∈ s then 0 else term α := by
    intro α; rw [AfrXi.val_sub, coeff_sub, AfrXi.val_sum, map_sum]
    simp_rw [val_monomialXi, coeff_monomial_eq_ite]
    by_cases hα : α ∈ s
    · rw [Finset.sum_eq_single α (fun β _ hβα ↦ ite_eq_right (Ne.symm hβα))
        (fun hnot ↦ (hnot hα).elim), ite_eq_left rfl, sub_self, abs_zero, mul_zero, ite_eq_left hα]
    · rw [Finset.sum_eq_zero (fun β hβ ↦ ite_eq_right (fun (h : α = β) ↦ hα (h ▸ hβ))), sub_zero,
        ite_eq_right hα]
  simp_rw [hcoeff]
  have h1 : HasSum (fun α ↦ if α ∈ s then term α else 0) (∑ α ∈ s, term α) := by
    simpa using hasSum_sum_of_ne_finset_zero (L := .unconditional _)
      (fun α (hα : α ∉ s) ↦ ite_eq_right hα)
  have h2 : Summable (fun α ↦ if α ∈ s then 0 else term α) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact mul_nonneg (pow_nonneg hξ.le _) (abs_nonneg _); rfl])
      x.summable
  have hadd := h1.add h2.hasSum
  have hfun : (fun α ↦ (if α ∈ s then term α else 0) + (if α ∈ s then 0 else term α)) = term := by
    funext α; split_ifs <;> simp
  rw [hfun] at hadd; linarith [hadd.tsum_eq]
/-- Unconditional norm convergence $x = \sum_{j=0}^\infty x^{[j]}$ in $\mathrm{Afr}_n^\xi$. -/
theorem hasSum_homogPartXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (x : AfrXi n ξ hξ) :
    HasSum (fun j : ℕ ↦ homogPartXi j x) x := by
  have hsigma : HasSum (fun s : Σ j : ℕ, {α : Word n // wordLength α = j} ↦
      monomialXi n ξ hξ s.2.1 (coeff s.2.1 x.val)) x :=
    (Equiv.sigmaFiberEquiv (wordLength (n := n))).hasSum_iff.mpr (hasSum_monomialXi x)
  refine hsigma.sigma fun j ↦ ?_
  let e : {α : Word n // wordLength α = j} ≃ {α // α ∈ finiteWordsOfLength n j} :=
    Equiv.subtypeEquivRight fun α ↦ mem_finiteWordsOfLength.symm
  have hfin := hasSum_fintype fun α : {α // α ∈ finiteWordsOfLength n j} ↦
    monomialXi n ξ hξ α.1 (coeff α.1 x.val)
  rw [Finset.sum_coe_sort (finiteWordsOfLength n j)
    (fun α ↦ monomialXi n ξ hξ α (coeff α x.val)), ← homogPartXi_eq_sum] at hfin
  exact e.hasSum_iff.mpr hfin
instance instSeparableSpaceAfrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    TopologicalSpace.SeparableSpace (AfrXi n ξ hξ) := by
  let f : List (Word n × ℚ) → AfrXi n ξ hξ :=
    fun l ↦ (l.map fun p ↦ monomialXi n ξ hξ p.1 (p.2 : ℝ)).sum
  refine ⟨⟨Set.range f, Set.countable_range f, ?_⟩⟩
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨s, hs_lt⟩ := ((Metric.tendsto_nhds.mp (hasSum_monomialXi x)) (ε / 2) (half_pos hε)).exists
  have happrox : ∀ α : Word n, ∃ q : ℚ,
      ξ ^ wordLength α * |(q : ℝ) - coeff α x.val| < ε / (2 * (s.card + 1 : ℝ)) := by
    intro α
    obtain ⟨q, hq⟩ := exists_rat_btwn (lt_add_of_pos_right (coeff α x.val)
      (by positivity : 0 < ε / (2 * (s.card + 1 : ℝ)) / ξ ^ wordLength α))
    refine ⟨q, ?_⟩
    have habs : |(q : ℝ) - coeff α x.val| < ε / (2 * (s.card + 1 : ℝ)) / ξ ^ wordLength α := by
      rw [abs_of_pos (sub_pos.mpr hq.1)]; linarith [hq.2]
    exact (mul_lt_mul_of_pos_left habs (pow_pos hξ _)).trans_eq
      (mul_div_cancel₀ _ (pow_ne_zero _ hξ.ne'))
  choose q hq using happrox
  let l : List (Word n × ℚ) := s.toList.map fun α ↦ (α, q α)
  refine ⟨f l, ?_, ⟨l, rfl⟩⟩
  have hfl : f l = ∑ α ∈ s, monomialXi n ξ hξ α (q α : ℝ) := by
    simp only [f, l, List.map_map, Function.comp_def]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [Metric.mem_ball, hfl]
  have hne : (s.card + 1 : ℝ) ≠ 0 := by positivity
  have hdist2 : dist (∑ α ∈ s, monomialXi n ξ hξ α (q α : ℝ))
      (∑ α ∈ s, monomialXi n ξ hξ α (coeff α x.val)) < ε / 2 := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ α ∈ s, (monomialXi n ξ hξ α (q α : ℝ) - monomialXi n ξ hξ α (coeff α x.val))‖
        ≤ ∑ α ∈ s, ‖monomialXi n ξ hξ α (q α : ℝ) - monomialXi n ξ hξ α (coeff α x.val)‖ :=
          norm_sum_le _ _
      _ = ∑ α ∈ s, ξ ^ wordLength α * |(q α : ℝ) - coeff α x.val| := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hsub : monomialXi n ξ hξ α (q α : ℝ) - monomialXi n ξ hξ α (coeff α x.val) =
              monomialXi n ξ hξ α ((q α : ℝ) - coeff α x.val) := by
            apply AfrXi.ext; ext β; simp [coeff_monomial_eq_ite]; split_ifs <;> ring
          rw [hsub, norm_monomialXi]
      _ ≤ ∑ _α ∈ s, (ε / (2 * (s.card + 1 : ℝ))) := Finset.sum_le_sum fun α _ ↦ (hq α).le
      _ < (s.card + 1 : ℝ) * (ε / (2 * (s.card + 1 : ℝ))) := by
          simpa using mul_lt_mul_of_pos_right (by linarith : (s.card : ℝ) < s.card + 1)
            (by positivity : 0 < ε / (2 * (s.card + 1 : ℝ)))
      _ = ε / 2 := by field_simp
  linarith [dist_triangle (∑ α ∈ s, monomialXi n ξ hξ α (q α : ℝ))
    (∑ α ∈ s, monomialXi n ξ hξ α (coeff α x.val)) x]
instance instPolishSpaceAfrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : PolishSpace (AfrXi n ξ hξ) :=
  inferInstance

/-! ### Scaling endomorphisms $\mathcal{M}_t$, canonical isomorphisms, and $x^\circ$ -/

private theorem dilation_term_le {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {t : ℝ} (ht : |t| ≤ 1)
    (x : AfrComplete n) (α : Word n) :
    ξ ^ wordLength α * |coeff α (dilation t x)| ≤ ξ ^ wordLength α * |coeff α x| := by
  rw [coeff_dilation, abs_mul, abs_pow, mul_left_comm]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg t) ht)
    (mul_nonneg (pow_nonneg hξ (wordLength α)) (abs_nonneg (coeff α x)))
/-- Scaling endomorphism $\mathcal{M}_t : \mathrm{Afr}_n^\xi \to \mathrm{Afr}_n^\xi$ for
$|t| \le 1$. -/
def dilationXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (t : ℝ) (ht : |t| ≤ 1) :
    AfrXi n ξ hξ →ₐ[ℝ] AfrXi n ξ hξ where
  toFun x := ⟨dilation t x.val,
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hξ.le _) (abs_nonneg _))
      (dilation_term_le hξ.le ht x.val) x.summable⟩
  map_one' := AfrXi.ext (map_one _); map_mul' x y := AfrXi.ext (map_mul _ x.val y.val)
  map_zero' := AfrXi.ext (map_zero _); map_add' x y := AfrXi.ext (map_add _ x.val y.val)
  commutes' _ := AfrXi.ext (by simp)
@[simp] theorem val_dilationXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (t : ℝ) (ht : |t| ≤ 1)
    (x : AfrXi n ξ hξ) : (dilationXi t ht x).val = dilation t x.val := by rfl
theorem norm_dilationXi_le {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (t : ℝ) (ht : |t| ≤ 1)
    (x : AfrXi n ξ hξ) : ‖dilationXi t ht x‖ ≤ ‖x‖ :=
  (dilationXi t ht x).summable.tsum_le_tsum (dilation_term_le hξ.le ht x.val) x.summable
@[continuity, fun_prop]
theorem continuous_dilationXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (t : ℝ) (ht : |t| ≤ 1) :
    Continuous (dilationXi (n := n) (ξ := ξ) (hξ := hξ) t ht) :=
  ((dilationXi t ht).toLinearMap.mkContinuous 1 fun x ↦ by
    simpa using norm_dilationXi_le t ht x).continuous
/-- Underlying algebra homomorphism $\mathcal{M}_{\xi/\eta} : \mathrm{Afr}_n^\xi \to
\mathrm{Afr}_n^\eta$. -/
def dilationXiChange {n : ℕ} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    AfrXi n ξ hξ →ₐ[ℝ] AfrXi n η hη where
  toFun x := ⟨dilation (ξ / η) x.val, by
    have heq : (fun α : Word n ↦ η ^ wordLength α * |coeff α (dilation (ξ / η) x.val)|) =
        fun α ↦ ξ ^ wordLength α * |coeff α x.val| := funext fun α ↦ by
      rw [coeff_dilation, abs_mul, abs_pow, abs_of_pos (div_pos hξ hη), div_pow,
        ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hη.ne')]
    rw [AfrXiSet, Set.mem_ofPred_eq, heq]; exact x.summable⟩
  map_one' := AfrXi.ext (map_one _); map_mul' x y := AfrXi.ext (map_mul _ x.val y.val)
  map_zero' := AfrXi.ext (map_zero _); map_add' x y := AfrXi.ext (map_add _ x.val y.val)
  commutes' _ := AfrXi.ext (by simp)
/-- Canonical isometric $\mathbb{R}$-algebra isomorphism $\mathcal{M}_{\xi/\eta} :
\mathrm{Afr}_n^\xi \simeq \mathrm{Afr}_n^\eta$ for any $\xi, \eta > 0$. -/
def dilationXiIso {n : ℕ} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    AfrXi n ξ hξ ≃ₐ[ℝ] AfrXi n η hη :=
  AlgEquiv.ofAlgHom (dilationXiChange hξ hη) (dilationXiChange hη hξ)
    (AlgHom.ext fun x ↦ AfrXi.ext <| by
      change dilation (ξ / η) (dilation (η / ξ) x.val) = x.val
      rw [dilation_dilation, div_mul_div_cancel₀ hη.ne', div_self hξ.ne', dilation_one_param])
    (AlgHom.ext fun x ↦ AfrXi.ext <| by
      change dilation (η / ξ) (dilation (ξ / η) x.val) = x.val
      rw [dilation_dilation, div_mul_div_cancel₀ hξ.ne', div_self hη.ne', dilation_one_param])
@[simp] theorem val_dilationXiIso {n : ℕ} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (x : AfrXi n ξ hξ) :
    (dilationXiIso hξ hη x).val = dilation (ξ / η) x.val := by rfl
@[simp] theorem val_dilationXiIso_symm {n : ℕ} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (x : AfrXi n η hη) : ((dilationXiIso hξ hη).symm x).val = dilation (η / ξ) x.val := by rfl
@[simp] theorem norm_dilationXiIso {n : ℕ} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (x : AfrXi n ξ hξ) :
    ‖dilationXiIso hξ hη x‖ = ‖x‖ := by
  rw [AfrXi.norm_def, AfrXi.norm_def, xiNorm, xiNorm]; congr 1; funext α
  rw [val_dilationXiIso, coeff_dilation, abs_mul, abs_pow, abs_of_pos (div_pos hξ hη), div_pow,
    ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hη.ne')]
@[continuity, fun_prop]
theorem continuous_dilationXiIso {n : ℕ} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    Continuous (dilationXiIso (n := n) hξ hη) :=
  ((dilationXiIso hξ hη).toLinearMap.mkContinuous 1 fun x ↦ by simp [norm_dilationXiIso]).continuous
@[continuity, fun_prop]
theorem continuous_dilationXiIso_symm {n : ℕ} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    Continuous (dilationXiIso (n := n) hξ hη).symm :=
  ((dilationXiIso hξ hη).symm.toLinearMap.mkContinuous 1 fun x ↦ by
    have h := norm_dilationXiIso hη hξ x
    rw [AfrXi.norm_def, AfrXi.norm_def, val_dilationXiIso] at h
    change xiNorm ξ ((dilationXiIso hξ hη).symm x).val ≤ 1 * xiNorm η x.val
    rw [val_dilationXiIso_symm, h, one_mul]).continuous
private def wordRevEquiv (n : ℕ) : Word n ≃ Word n :=
  ⟨wordReverse, wordReverse, wordReverse_wordReverse, wordReverse_wordReverse⟩
/-- Isometric anti-automorphism $x \mapsto x^\circ$ on $\mathrm{Afr}_n^\xi$. -/
def starCircXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} : AfrXi n ξ hξ →ₗᵢ[ℝ] AfrXi n ξ hξ where
  toFun x := ⟨starCirc x.val, by
    simpa [AfrXiSet, wordRevEquiv, Function.comp_def, coeff_starCirc, abs_mul, abs_pow,
      wordLength_wordReverse] using (wordRevEquiv n).summable_iff.mpr x.summable⟩
  map_add' x y := AfrXi.ext (map_add starCirc x.val y.val)
  map_smul' r x := AfrXi.ext (map_smul starCirc r x.val)
  norm_map' x := by
    rw [AfrXi.norm_def, AfrXi.norm_def, xiNorm, xiNorm]
    simpa [wordRevEquiv, Function.comp_def, coeff_starCirc, abs_mul, abs_pow,
      wordLength_wordReverse] using
      (wordRevEquiv n).tsum_eq (fun α : Word n ↦ ξ ^ wordLength α * |coeff α x.val|)
@[simp] theorem val_starCircXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (x : AfrXi n ξ hξ) :
    (starCircXi x).val = starCirc x.val := by rfl
theorem starCircXi_mul {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (x y : AfrXi n ξ hξ) :
    starCircXi (x * y) = starCircXi y * starCircXi x := AfrXi.ext (starCirc_mul x.val y.val)
/-! ### The Fréchet algebra $\mathrm{Afr}_n^\infty = \bigcap_{\xi > 0} \mathrm{Afr}_n^\xi$ -/
/-- The Fréchet algebra $\mathrm{Afr}_n^\infty = \bigcap_{\xi > 0} \mathrm{Afr}_n^\xi$ of entire
associative series. -/
@[ext]
structure AfrInfty (n : ℕ) : Type where
  /-- The underlying formal associative series. -/
  val : AfrComplete n
  /-- Finite weighted $\ell^1$-norm for every $\xi > 0$. -/
  mem_xi : ∀ {ξ : ℝ}, 0 < ξ → val ∈ AfrXiSet n ξ
namespace AfrInfty
variable {n : ℕ}
instance instZero : Zero (AfrInfty n) := ⟨⟨0, fun _ ↦ zero_mem_AfrXiSet n _⟩⟩
instance instOne : One (AfrInfty n) := ⟨⟨1, fun _ ↦ one_mem_AfrXiSet n _⟩⟩
instance instAdd : Add (AfrInfty n) :=
  ⟨fun x y ↦ ⟨x.val + y.val, fun hξ ↦ add_mem_AfrXiSet hξ.le (x.mem_xi hξ) (y.mem_xi hξ)⟩⟩
instance instNeg : Neg (AfrInfty n) := ⟨fun x ↦ ⟨-x.val, fun hξ ↦ neg_mem_AfrXiSet (x.mem_xi hξ)⟩⟩
instance instSub : Sub (AfrInfty n) :=
  ⟨fun x y ↦ ⟨x.val - y.val, fun hξ ↦ sub_mem_AfrXiSet hξ.le (x.mem_xi hξ) (y.mem_xi hξ)⟩⟩
instance instMul : Mul (AfrInfty n) :=
  ⟨fun x y ↦ ⟨x.val * y.val, fun hξ ↦ mul_mem_AfrXiSet hξ.le (x.mem_xi hξ) (y.mem_xi hξ)⟩⟩
instance instSMul : SMul ℝ (AfrInfty n) :=
  ⟨fun r x ↦ ⟨r • x.val, fun hξ ↦ smul_mem_AfrXiSet r (x.mem_xi hξ)⟩⟩
@[simp] theorem val_zero : (0 : AfrInfty n).val = 0 := rfl
@[simp] theorem val_one : (1 : AfrInfty n).val = 1 := rfl
@[simp] theorem val_add (x y : AfrInfty n) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : AfrInfty n) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : AfrInfty n) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_mul (x y : AfrInfty n) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_smul (r : ℝ) (x : AfrInfty n) : (r • x).val = r • x.val := rfl
instance instRing : Ring (AfrInfty n) where
  add_assoc a b c := AfrInfty.ext (add_assoc a.val b.val c.val)
  zero_add a := AfrInfty.ext (zero_add a.val); add_zero a := AfrInfty.ext (add_zero a.val)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := AfrInfty.ext (neg_add_cancel a.val)
  add_comm a b := AfrInfty.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := AfrInfty.ext (sub_eq_add_neg a.val b.val)
  left_distrib a b c := AfrInfty.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := AfrInfty.ext (right_distrib a.val b.val c.val)
  zero_mul a := AfrInfty.ext (zero_mul a.val); mul_zero a := AfrInfty.ext (mul_zero a.val)
  mul_assoc a b c := AfrInfty.ext (mul_assoc a.val b.val c.val)
  one_mul a := AfrInfty.ext (one_mul a.val); mul_one a := AfrInfty.ext (mul_one a.val)
  natCast k := ⟨(k : AfrComplete n), fun _ ↦ by
    simpa [← Algebra.algebraMap_eq_smul_one, map_natCast] using
      smul_mem_AfrXiSet (k : ℝ) (one_mem_AfrXiSet n _)⟩
  natCast_zero := AfrInfty.ext Nat.cast_zero; natCast_succ k := AfrInfty.ext (Nat.cast_succ k)
  intCast k := ⟨(k : AfrComplete n), fun _ ↦ by
    simpa [← Algebra.algebraMap_eq_smul_one, map_intCast] using
      smul_mem_AfrXiSet (k : ℝ) (one_mem_AfrXiSet n _)⟩
  intCast_ofNat k := AfrInfty.ext (Int.cast_natCast k)
  intCast_negSucc k := AfrInfty.ext (Int.cast_negSucc k)
instance instAlgebra : Algebra ℝ (AfrInfty n) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : AfrInfty n)
      map_one' := AfrInfty.ext (one_smul ℝ (1 : AfrComplete n))
      map_mul' := fun r s ↦ AfrInfty.ext (by
        change (r * s) • (1 : AfrComplete n) = (r • (1 : AfrComplete n)) * (s • (1 : AfrComplete n))
        rw [smul_mul_smul_comm, mul_one])
      map_zero' := AfrInfty.ext (zero_smul ℝ (1 : AfrComplete n))
      map_add' := fun r s ↦ AfrInfty.ext (add_smul r s (1 : AfrComplete n)) }
  commutes' r x := AfrInfty.ext (by simp [val_mul, val_smul])
  smul_def' r x := AfrInfty.ext (by simp [val_mul, val_smul])
@[simp] theorem val_algebraMap (r : ℝ) :
    (algebraMap ℝ (AfrInfty n) r).val = algebraMap ℝ (AfrComplete n) r := by
  change (r • (1 : AfrInfty n)).val = _; rw [val_smul, val_one, Algebra.algebraMap_eq_smul_one]
instance instNontrivial : Nontrivial (AfrInfty n) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg AfrInfty.val h)⟩⟩
instance instLieRing : LieRing (AfrInfty n) := LieRing.ofAssociativeRing
instance instLieAlgebra : LieAlgebra ℝ (AfrInfty n) := LieAlgebra.ofAssociativeAlgebra
@[simp] theorem val_lie (x y : AfrInfty n) : (⁅x, y⁆ : AfrInfty n).val = ⁅x.val, y.val⁆ := rfl
/-- Canonical $\mathbb{R}$-algebra homomorphism $\mathrm{Afr}_n^\infty \hookrightarrow
\mathrm{Afr}_n^\xi$. -/
def toAfrXi (ξ : ℝ) (hξ : 0 < ξ) : AfrInfty n →ₐ[ℝ] AfrXi n ξ hξ where
  toFun x := ⟨x.val, x.mem_xi hξ⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' _ := AfrXi.ext (by simp)
@[simp] theorem val_toAfrXi (ξ : ℝ) (hξ : 0 < ξ) (x : AfrInfty n) :
    (toAfrXi ξ hξ x).val = x.val := by rfl
/-- Diagonal embedding $\mathrm{Afr}_n^\infty \hookrightarrow \prod_{k \in \mathbb{N}}
\mathrm{Afr}_n^{k + 1}$ inducing the Fréchet uniform structure. -/
def toSeq (n : ℕ) : AfrInfty n → ∀ k : ℕ, AfrXi n ((k : ℝ) + 1) (by positivity) :=
  fun x k ↦ toAfrXi ((k : ℝ) + 1) (by positivity) x
instance instUniformSpace (n : ℕ) : UniformSpace (AfrInfty n) :=
  UniformSpace.comap (toSeq n) inferInstance
theorem isUniformInducing_toSeq (n : ℕ) : IsUniformInducing (toSeq n) := ⟨rfl⟩
theorem toSeq_injective (n : ℕ) : Function.Injective (toSeq n) :=
  fun _ _ hxy ↦ AfrInfty.ext (congrArg AfrXi.val (congrFun hxy 0))
theorem isUniformEmbedding_toSeq (n : ℕ) : IsUniformEmbedding (toSeq n) :=
  ⟨isUniformInducing_toSeq n, toSeq_injective n⟩
theorem isClosed_range_toSeq (n : ℕ) : IsClosed (Set.range (toSeq n)) := by
  have heq : Set.range (toSeq n) =
      ⋂ k : ℕ, {f : ∀ j : ℕ, AfrXi n ((j : ℝ) + 1) (by positivity) |
        AfrXi.toAfrComplete n ((k : ℝ) + 1) (by positivity) (f k) =
        AfrXi.toAfrComplete n ((0 : ℕ) + 1 : ℝ) (by positivity) (f 0)} := by
    ext f; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq, AfrXi.toAfrComplete_apply]
    refine ⟨by rintro ⟨x, rfl⟩ k; rfl, fun hf ↦ ⟨⟨(f 0).val, fun {ξ} hξ ↦ ?_⟩, ?_⟩⟩
    · obtain ⟨k, hk⟩ := exists_nat_gt ξ
      have hmem : (f 0).val ∈ AfrXiSet n ((k : ℝ) + 1) := (hf k) ▸ (f k).summable
      exact mem_AfrXiSet_of_le hξ.le (by linarith) hmem
    · funext k; exact AfrXi.ext (hf k).symm
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_eq
    ((AfrXi.continuous_toAfrComplete n _ _).comp (continuous_apply k))
    ((AfrXi.continuous_toAfrComplete n _ _).comp (continuous_apply 0))
theorem isClosedEmbedding_toSeq (n : ℕ) : Topology.IsClosedEmbedding (toSeq n) :=
  ⟨(isUniformEmbedding_toSeq n).isEmbedding, isClosed_range_toSeq n⟩
instance instT2Space (n : ℕ) : T2Space (AfrInfty n) :=
  (isUniformEmbedding_toSeq n).isEmbedding.t2Space
instance instCompleteSpace (n : ℕ) : CompleteSpace (AfrInfty n) :=
  (completeSpace_iff_isComplete_range (isUniformInducing_toSeq n)).mpr
    (isClosed_range_toSeq n).isComplete
instance instPolishSpace (n : ℕ) : PolishSpace (AfrInfty n) :=
  (isClosedEmbedding_toSeq n).polishSpace
instance instSeparableSpace (n : ℕ) : TopologicalSpace.SeparableSpace (AfrInfty n) := inferInstance
theorem continuous_iff_forall_toSeq {X : Type*} [TopologicalSpace X] {f : X → AfrInfty n} :
    Continuous f ↔
      ∀ k : ℕ, Continuous (fun x ↦ toAfrXi ((k : ℝ) + 1) (by positivity) (f x)) := by
  rw [(isUniformEmbedding_toSeq n).isInducing.continuous_iff, continuous_pi_iff]; rfl
@[continuity, fun_prop]
theorem continuous_toAfrXi (ξ : ℝ) (hξ : 0 < ξ) : Continuous (toAfrXi (n := n) ξ hξ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ξ
  exact (AfrXi.continuous_ofLe hξ (by positivity : (0 : ℝ) < (k : ℝ) + 1) (by linarith)).comp
    ((continuous_apply k).comp (isClosedEmbedding_toSeq n).continuous)
instance instIsTopologicalAddGroup (n : ℕ) : IsTopologicalAddGroup (AfrInfty n) where
  continuous_add := by
    rw [continuous_iff_forall_toSeq]; intro k; simp only [map_add]
    exact ((continuous_toAfrXi _ _).comp continuous_fst).add
      ((continuous_toAfrXi _ _).comp continuous_snd)
  continuous_neg := by
    rw [continuous_iff_forall_toSeq]; intro k; simp only [map_neg]
    exact (continuous_toAfrXi _ _).neg
instance instContinuousSMul (n : ℕ) : ContinuousSMul ℝ (AfrInfty n) where
  continuous_smul := by
    rw [continuous_iff_forall_toSeq]; intro k; simp only [map_smul]
    exact continuous_fst.smul ((continuous_toAfrXi _ _).comp continuous_snd)
instance instContinuousMul (n : ℕ) : ContinuousMul (AfrInfty n) where
  continuous_mul := by
    rw [continuous_iff_forall_toSeq]; intro k; simp only [map_mul]
    exact ((continuous_toAfrXi _ _).comp continuous_fst).mul
      ((continuous_toAfrXi _ _).comp continuous_snd)
instance instIsTopologicalRing (n : ℕ) : IsTopologicalRing (AfrInfty n) where
@[continuity, fun_prop]
theorem continuous_lie (n : ℕ) : Continuous (fun p : AfrInfty n × AfrInfty n ↦ ⁅p.1, p.2⁆) := by
  change Continuous (fun p : AfrInfty n × AfrInfty n ↦ p.1 * p.2 - p.2 * p.1); fun_prop
/-- Canonical continuous injective algebra homomorphism $\mathrm{Afr}_n^\infty \hookrightarrow
\overline{\mathrm{Afr}}_n$. -/
def toAfrComplete (n : ℕ) : AfrInfty n →ₐ[ℝ] AfrComplete n where
  toFun x := x.val
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' _ := val_algebraMap _
@[simp] theorem toAfrComplete_apply (x : AfrInfty n) : toAfrComplete n x = x.val := by rfl
theorem toAfrComplete_injective (n : ℕ) : Function.Injective (toAfrComplete n) :=
  fun _ _ h ↦ AfrInfty.ext h
@[continuity, fun_prop]
theorem continuous_toAfrComplete (n : ℕ) : Continuous (toAfrComplete n) :=
  (AfrXi.continuous_toAfrComplete n 1 zero_lt_one).comp (continuous_toAfrXi 1 zero_lt_one)

end AfrInfty

/-- The countable family of norms $\|x\|_{k+1}$ generating the Fréchet topology of
$\mathrm{Afr}_n^\infty$. -/
def afrInftySeminorm (n : ℕ) : SeminormFamily ℝ (AfrInfty n) ℕ :=
  fun k ↦ (normSeminorm ℝ (AfrXi n ((k : ℝ) + 1) (by positivity))).comp
    (AfrInfty.toAfrXi ((k : ℝ) + 1) (by positivity)).toLinearMap
@[simp] theorem afrInftySeminorm_apply {n : ℕ} (k : ℕ) (x : AfrInfty n) :
    afrInftySeminorm n k x = ‖AfrInfty.toAfrXi ((k : ℝ) + 1) (by positivity) x‖ := by rfl
/-- The Fréchet topology on $\mathrm{Afr}_n^\infty$ is generated by `afrInftySeminorm n`. -/
theorem withSeminorms_afrInftySeminorm (n : ℕ) : WithSeminorms (afrInftySeminorm n) := by
  have hpi : WithSeminorms (SeminormFamily.sigma fun k : ℕ ↦ SeminormFamily.comp
      (fun _ : Unit ↦ normSeminorm ℝ (AfrXi n ((k : ℝ) + 1) (by positivity)))
      (LinearMap.proj (R := ℝ) (φ := fun j : ℕ ↦ AfrXi n ((j : ℝ) + 1) (by positivity)) k)) :=
    withSeminorms_pi fun k ↦ norm_withSeminorms ℝ (AfrXi n ((k : ℝ) + 1) (by positivity))
  let toSeqLin : AfrInfty n →ₗ[ℝ] ∀ k : ℕ, AfrXi n ((k : ℝ) + 1) (by positivity) :=
    { toFun := AfrInfty.toSeq n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ((AfrInfty.isClosedEmbedding_toSeq n).isInducing.withSeminorms (f := toSeqLin) hpi
    ).congr_equiv (Equiv.sigmaUnique ℕ fun _ ↦ Unit).symm
/-- The monomial $c \omega^\alpha \in \mathrm{Afr}_n^\infty$. -/
def monomialInfty (n : ℕ) (α : Word n) (c : ℝ) : AfrInfty n :=
  ⟨monomial α c, fun {ξ} hξ ↦ (monomialXi n ξ hξ α c).summable⟩
@[simp] theorem val_monomialInfty {n : ℕ} (α : Word n) (c : ℝ) :
    (monomialInfty n α c).val = monomial α c := by rfl
/-- The $j$-th canonical generator $\omega_j \in \mathrm{Afr}_n^\infty$. -/
def omegaInfty (n : ℕ) (j : Fin n) : AfrInfty n := monomialInfty n (FreeMonoid.of j) 1
@[simp] theorem val_omegaInfty {n : ℕ} (j : Fin n) : (omegaInfty n j).val = omega n j :=
  val_omegaXi (ξ := 1) (hξ := zero_lt_one) j
/-- Canonical $\mathbb{R}$-algebra embedding $\mathrm{Afr}_n \hookrightarrow
\mathrm{Afr}_n^\infty$. -/
def afrToInfty (n : ℕ) : Afr n →ₐ[ℝ] AfrInfty n := FreeAlgebra.lift ℝ (omegaInfty n)
@[simp] theorem afrToInfty_omegaAfr {n : ℕ} (j : Fin n) :
    afrToInfty n (omegaAfr n j) = omegaInfty n j := by simp [afrToInfty, omegaAfr_def]
@[simp] theorem val_afrToInfty {n : ℕ} (x : Afr n) :
    (afrToInfty n x).val = afrToComplete n x := by
  have halg : (AfrInfty.toAfrComplete n).comp (afrToInfty n) = afrToComplete n := by
    apply FreeAlgebra.hom_ext; ext j
    simp only [Function.comp_apply, AlgHom.comp_apply, ← omegaAfr_def, afrToInfty_omegaAfr,
      AfrInfty.toAfrComplete_apply, val_omegaInfty, afrToComplete_omegaAfr]
  exact DFunLike.congr_fun halg x
@[simp] theorem toAfrXi_afrToInfty {n : ℕ} (ξ : ℝ) (hξ : 0 < ξ) (x : Afr n) :
    AfrInfty.toAfrXi ξ hξ (afrToInfty n x) = afrToXi n ξ hξ x := AfrXi.ext (by simp)
/-- Homogeneous projection $x \mapsto x^{[j]}$ on $\mathrm{Afr}_n^\infty$. -/
def homogPartInfty {n : ℕ} (j : ℕ) : AfrInfty n →ₗ[ℝ] AfrInfty n where
  toFun x := ⟨homogPart j x.val, fun {ξ} hξ ↦ (homogPartXi j (AfrInfty.toAfrXi ξ hξ x)).summable⟩
  map_add' x y := AfrInfty.ext (map_add (homogPart j) x.val y.val)
  map_smul' r x := AfrInfty.ext (map_smul (homogPart j) r x.val)
@[simp] theorem val_homogPartInfty {n : ℕ} (j : ℕ) (x : AfrInfty n) :
    (homogPartInfty j x).val = homogPart j x.val := by rfl
theorem hasSum_monomialInfty {n : ℕ} (x : AfrInfty n) :
    HasSum (fun α : Word n ↦ monomialInfty n α (coeff α x.val)) x := by
  rw [HasSum, (AfrInfty.isUniformEmbedding_toSeq n).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro k; have hk := hasSum_monomialXi (AfrInfty.toAfrXi ((k : ℝ) + 1) (by positivity) x)
  rw [HasSum] at hk; convert hk using 2
  · rename_i s'; apply AfrXi.ext
    change (AfrInfty.toAfrComplete n (∑ α ∈ s', monomialInfty n α (coeff α x.val))) =
      (AfrXi.toAfrComplete n _ _ (∑ α ∈ s', monomialXi n _ _ α (coeff α x.val)))
    simp only [map_sum, AfrInfty.toAfrComplete_apply, AfrXi.toAfrComplete_apply,
      val_monomialInfty, val_monomialXi]
  · rfl
theorem hasSum_homogPartInfty {n : ℕ} (x : AfrInfty n) :
    HasSum (fun j : ℕ ↦ homogPartInfty j x) x := by
  rw [HasSum, (AfrInfty.isUniformEmbedding_toSeq n).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro k; have hk := hasSum_homogPartXi (AfrInfty.toAfrXi ((k : ℝ) + 1) (by positivity) x)
  rw [HasSum] at hk; convert hk using 2
  · rename_i s'; apply AfrXi.ext
    change (AfrInfty.toAfrComplete n (∑ j ∈ s', homogPartInfty j x)) =
      (AfrXi.toAfrComplete n _ _ (∑ j ∈ s', homogPartXi j _))
    simp only [map_sum, AfrInfty.toAfrComplete_apply, AfrXi.toAfrComplete_apply,
      val_homogPartInfty, val_homogPartXi, AfrInfty.val_toAfrXi]
  · rfl
/-- Scaling endomorphism $\mathcal{M}_t : \mathrm{Afr}_n^\infty \to \mathrm{Afr}_n^\infty$ for
any $t \in \mathbb{R}$. -/
def dilationInfty {n : ℕ} (t : ℝ) : AfrInfty n →ₐ[ℝ] AfrInfty n where
  toFun x := ⟨dilation t x.val, fun {ξ} hξ ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hξ.le _) (abs_nonneg _))
      (fun α ↦ ?_) (x.mem_xi (by positivity : 0 < ξ * (|t| + 1)))
    rw [coeff_dilation, abs_mul, abs_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _) (pow_nonneg hξ.le _)) (abs_nonneg _)⟩
  map_one' := AfrInfty.ext (map_one _); map_mul' x y := AfrInfty.ext (map_mul _ x.val y.val)
  map_zero' := AfrInfty.ext (map_zero _); map_add' x y := AfrInfty.ext (map_add _ x.val y.val)
  commutes' _ := AfrInfty.ext (by simp)
@[simp] theorem val_dilationInfty {n : ℕ} (t : ℝ) (x : AfrInfty n) :
    (dilationInfty t x).val = dilation t x.val := by rfl
/-- Scaling automorphism $\mathcal{M}_t$ of $\mathrm{Afr}_n^\infty$ for $t \neq 0$. -/
def dilationInftyEquiv {n : ℕ} {t : ℝ} (ht : t ≠ 0) : AfrInfty n ≃ₐ[ℝ] AfrInfty n :=
  AlgEquiv.ofAlgHom (dilationInfty t) (dilationInfty t⁻¹)
    (AlgHom.ext fun x ↦ AfrInfty.ext <| by simp [mul_inv_cancel₀ ht])
    (AlgHom.ext fun x ↦ AfrInfty.ext <| by simp [inv_mul_cancel₀ ht])
/-- Continuous anti-automorphism $x \mapsto x^\circ$ on $\mathrm{Afr}_n^\infty$. -/
def starCircInfty {n : ℕ} : AfrInfty n →ₗ[ℝ] AfrInfty n where
  toFun x := ⟨starCirc x.val, fun {ξ} hξ ↦ (starCircXi (AfrInfty.toAfrXi ξ hξ x)).summable⟩
  map_add' x y := AfrInfty.ext (map_add starCirc x.val y.val)
  map_smul' r x := AfrInfty.ext (map_smul starCirc r x.val)
@[simp] theorem val_starCircInfty {n : ℕ} (x : AfrInfty n) :
    (starCircInfty x).val = starCirc x.val := by rfl
theorem starCircInfty_mul {n : ℕ} (x y : AfrInfty n) :
    starCircInfty (x * y) = starCircInfty y * starCircInfty x :=
  AfrInfty.ext (starCirc_mul x.val y.val)
@[continuity, fun_prop]
theorem continuous_starCircInfty (n : ℕ) : Continuous (starCircInfty (n := n)) := by
  rw [AfrInfty.continuous_iff_forall_toSeq]; intro k
  exact starCircXi.continuous.comp (AfrInfty.continuous_toAfrXi _ _)

/-! ### Proposition 2.1 (`pr:map`): Continuous extensions to Banach and operator algebras -/

/-- Monoid evaluation $B^\alpha = B_{\alpha_1} \cdots B_{\alpha_k}$ of a word $\alpha$. -/
def wordProd {n : ℕ} {B : Type*} [Monoid B] (b : Fin n → B) : Word n →* B := FreeMonoid.lift b
@[simp] theorem wordProd_one {n : ℕ} {B : Type*} [Monoid B] (b : Fin n → B) :
    wordProd b (1 : Word n) = 1 := map_one _
@[simp] theorem wordProd_of {n : ℕ} {B : Type*} [Monoid B] (b : Fin n → B) (j : Fin n) :
    wordProd b (FreeMonoid.of j) = b j := FreeMonoid.lift_eval_of b j
@[simp] theorem wordProd_mul {n : ℕ} {B : Type*} [Monoid B] (b : Fin n → B) (α β : Word n) :
    wordProd b (α * β) = wordProd b α * wordProd b β := map_mul _ α β
private theorem norm_wordProd_le_pow_of_ne_one {n : ℕ} {B : Type*} [NormedRing B] {ξ : ℝ}
    (hξ : 0 ≤ ξ) {b : Fin n → B} (hb : ∀ j, ‖b j‖ ≤ ξ) {α : Word n} (hα : α ≠ 1) :
    ‖wordProd b α‖ ≤ ξ ^ wordLength α := by
  induction α using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => exact (hα rfl).elim
    | cons a l ih =>
      cases l with
      | nil => simpa [wordProd, wordLength_mul, wordLength_of, FreeMonoid.ofList_cons,
          FreeMonoid.ofList_nil] using hb a
      | cons c l' =>
        have hne : FreeMonoid.ofList (c :: l') ≠ 1 := fun h ↦ by
          have := congrArg FreeMonoid.toList h; simp at this
        rw [FreeMonoid.ofList_cons, wordProd_mul, wordProd_of, wordLength_mul, wordLength_of,
          pow_add, pow_one]
        exact (norm_mul_le _ _).trans (mul_le_mul (hb a) (ih hne) (norm_nonneg _) hξ)
theorem norm_wordProd_le {n : ℕ} {B : Type*} [NormedRing B] {ξ : ℝ} (hξ : 0 ≤ ξ)
    {b : Fin n → B} (hb : ∀ j, ‖b j‖ ≤ ξ) (α : Word n) :
    ‖wordProd b α‖ ≤ max 1 ‖(1 : B)‖ * ξ ^ wordLength α := by
  by_cases hα : α = 1
  · subst hα; simp
  · exact (norm_wordProd_le_pow_of_ne_one hξ hb hα).trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ‖(1 : B)‖) (pow_nonneg hξ _))
private theorem summable_norm_evalTerm {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] {b : Fin n → B} (hb : ∀ j, ‖b j‖ ≤ ξ) (x : AfrXi n ξ hξ) :
    Summable fun α : Word n ↦ ‖coeff α x.val • wordProd b α‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_)
    (x.summable.mul_left (max 1 ‖(1 : B)‖))
  calc ‖coeff α x.val • wordProd b α‖
      = |coeff α x.val| * ‖wordProd b α‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |coeff α x.val| * (max 1 ‖(1 : B)‖ * ξ ^ wordLength α) :=
        mul_le_mul_of_nonneg_left (norm_wordProd_le hξ.le hb α) (abs_nonneg _)
    _ = max 1 ‖(1 : B)‖ * (ξ ^ wordLength α * |coeff α x.val|) := by ring
private theorem tsum_evalTerm_mul {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {b : Fin n → B} (hb : ∀ j, ‖b j‖ ≤ ξ)
    (x y : AfrXi n ξ hξ) :
    (∑' α : Word n, coeff α x.val • wordProd b α) *
        (∑' β : Word n, coeff β y.val • wordProd b β) =
      ∑' α : Word n, coeff α (x * y).val • wordProd b α := by
  have hx := summable_norm_evalTerm hb x; have hy := summable_norm_evalTerm hb y
  rw [tsum_mul_tsum_of_summable_norm hx hy]
  have hsigma := (Equiv.sigmaFiberEquiv (fun p : Word n × Word n ↦ p.1 * p.2)).hasSum_iff.mpr
    (summable_mul_of_summable_norm hx hy).hasSum
  refine (hsigma.sigma fun α ↦ ?_).tsum_eq.symm
  let e : {p : Word n × Word n // p.1 * p.2 = α} ≃ {p // p ∈ Finset.mulAntidiagonal α} :=
    ⟨fun p ↦ ⟨p.1, Finset.mem_mulAntidiagonal.mpr p.2⟩,
      fun p ↦ ⟨p.1, Finset.mem_mulAntidiagonal.mp p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfin := hasSum_fintype fun q : {p // p ∈ Finset.mulAntidiagonal α} ↦
    (coeff q.1.1 x.val • wordProd b q.1.1) * (coeff q.1.2 y.val • wordProd b q.1.2)
  rw [Finset.sum_coe_sort (Finset.mulAntidiagonal α) (fun p ↦
    (coeff p.1 x.val • wordProd b p.1) * (coeff p.2 y.val • wordProd b p.2))] at hfin
  have hsum_eq : ∑ p ∈ Finset.mulAntidiagonal α,
        (coeff p.1 x.val • wordProd b p.1) * (coeff p.2 y.val • wordProd b p.2) =
      coeff α (x * y).val • wordProd b α := by
    rw [AfrXi.val_mul, coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [smul_mul_smul_comm, ← wordProd_mul, Finset.mem_mulAntidiagonal.mp hp]
  rw [hsum_eq] at hfin; exact e.hasSum_iff.mpr hfin
/-- Continuous $\mathbb{R}$-algebra homomorphism $\mathrm{Afr}_n^\xi \to B$ into a complete
normed algebra $B$ extending $\omega_j \mapsto b_j$ when $\|b_j\| \le \xi$. -/
def evalBanachXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (b : Fin n → B) (hb : ∀ j, ‖b j‖ ≤ ξ) : AfrXi n ξ hξ →ₐ[ℝ] B where
  toFun x := ∑' α : Word n, coeff α x.val • wordProd b α
  map_one' := by rw [tsum_eq_single (1 : Word n)]; · simp
                 · intro α hα; simp [coeff_one_of_ne hα]
  map_mul' x y := (tsum_evalTerm_mul hb x y).symm
  map_zero' := by simp
  map_add' x y := by
    simpa [add_smul] using
      (((summable_norm_evalTerm hb x).of_norm).hasSum.add
        ((summable_norm_evalTerm hb y).of_norm).hasSum).tsum_eq
  commutes' r := by rw [tsum_eq_single (1 : Word n)]
                    · simp [Algebra.algebraMap_eq_smul_one]
                    · intro α hα; simp [coeff_algebraMap_eq_ite, hα]
@[simp] theorem evalBanachXi_monomialXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (b : Fin n → B) (hb : ∀ j, ‖b j‖ ≤ ξ)
    (α : Word n) (c : ℝ) : evalBanachXi b hb (monomialXi n ξ hξ α c) = c • wordProd b α := by
  change ∑' β : Word n, coeff β (monomial α c) • wordProd b β = c • wordProd b α
  rw [tsum_eq_single α]; · simp
  · intro β hβ; simp [coeff_monomial_of_ne hβ]
@[simp] theorem evalBanachXi_omegaXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (b : Fin n → B) (hb : ∀ j, ‖b j‖ ≤ ξ) (j : Fin n) :
    evalBanachXi b hb (omegaXi n ξ hξ j) = b j := by simp [omegaXi]
theorem evalBanachXi_afrToXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (b : Fin n → B) (hb : ∀ j, ‖b j‖ ≤ ξ) :
    (evalBanachXi b hb).comp (afrToXi n ξ hξ) = FreeAlgebra.lift ℝ b := by
  apply FreeAlgebra.hom_ext; ext j
  simp only [Function.comp_apply, AlgHom.comp_apply, ← omegaAfr_def, afrToXi_omegaAfr,
    evalBanachXi_omegaXi]
  rw [omegaAfr_def, FreeAlgebra.lift_ι_apply]
theorem norm_evalBanachXi_le_max {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (b : Fin n → B) (hb : ∀ j, ‖b j‖ ≤ ξ)
    (x : AfrXi n ξ hξ) : ‖evalBanachXi b hb x‖ ≤ max 1 ‖(1 : B)‖ * ‖x‖ := by
  have hnorm := summable_norm_evalTerm hb x
  calc ‖∑' α : Word n, coeff α x.val • wordProd b α‖
      ≤ ∑' α : Word n, ‖coeff α x.val • wordProd b α‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' α : Word n, max 1 ‖(1 : B)‖ * (ξ ^ wordLength α * |coeff α x.val|) :=
        hnorm.tsum_le_tsum (fun α ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          calc |coeff α x.val| * ‖wordProd b α‖
              ≤ |coeff α x.val| * (max 1 ‖(1 : B)‖ * ξ ^ wordLength α) :=
                mul_le_mul_of_nonneg_left (norm_wordProd_le hξ.le hb α) (abs_nonneg _)
            _ = max 1 ‖(1 : B)‖ * (ξ ^ wordLength α * |coeff α x.val|) := by ring)
          (x.summable.mul_left _)
    _ = max 1 ‖(1 : B)‖ * ‖x‖ := by rw [tsum_mul_left]; rfl
/-- Sharp norm bound $\| \Phi(x) \| \le \|x\|_\xi$ when $\|1_B\| \le 1$ (`main.tex:900-908`). -/
theorem norm_evalBanachXi_le {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (h1 : ‖(1 : B)‖ ≤ 1) (b : Fin n → B)
    (hb : ∀ j, ‖b j‖ ≤ ξ) (x : AfrXi n ξ hξ) : ‖evalBanachXi b hb x‖ ≤ ‖x‖ := by
  simpa [max_eq_left h1] using norm_evalBanachXi_le_max b hb x
@[continuity, fun_prop]
theorem continuous_evalBanachXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (b : Fin n → B) (hb : ∀ j, ‖b j‖ ≤ ξ) :
    Continuous (evalBanachXi (hξ := hξ) b hb) :=
  ((evalBanachXi b hb).toLinearMap.mkContinuous (max 1 ‖(1 : B)‖)
    (norm_evalBanachXi_le_max b hb)).continuous
private theorem algHom_monomialAfr {n : ℕ} {A B : Type*} [Ring A] [Algebra ℝ A]
    [Ring B] [Algebra ℝ B] {b : Fin n → B} (Φ : A →ₐ[ℝ] B) (f : Afr n →ₐ[ℝ] A)
    (hgen : ∀ j, Φ (f (omegaAfr n j)) = b j) (α : Word n) :
    Φ (f (monomialAfr α)) = wordProd b α := by
  induction α using FreeMonoid.recOn with
  | ofList l => induction l with
    | nil => simp [FreeMonoid.ofList_nil]
    | cons a l ih => rw [FreeMonoid.ofList_cons, monomialAfr_mul, map_mul, map_mul,
        monomialAfr_of, hgen a, ih, wordProd_mul, wordProd_of]
theorem evalBanachXi_unique {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {b : Fin n → B} (hb : ∀ j, ‖b j‖ ≤ ξ)
    {Φ : AfrXi n ξ hξ →ₐ[ℝ] B} (hΦ : Continuous Φ)
    (hgen : ∀ j, Φ (omegaXi n ξ hξ j) = b j) : Φ = evalBanachXi b hb := by
  have hmon : ∀ (α : Word n) (c : ℝ), Φ (monomialXi n ξ hξ α c) = c • wordProd b α := fun α c ↦ by
    have hsmul : monomialXi n ξ hξ α c = c • afrToXi n ξ hξ (monomialAfr α) :=
      AfrXi.ext (by ext β; simp [coeff_monomial_eq_ite])
    rw [hsmul, map_smul, algHom_monomialAfr Φ (afrToXi n ξ hξ) (by simpa using hgen)]
  ext x
  have h2 : HasSum (fun α : Word n ↦ Φ (monomialXi n ξ hξ α (coeff α x.val)))
      (evalBanachXi b hb x) := by simp_rw [hmon]; exact (summable_norm_evalTerm hb x).of_norm.hasSum
  exact ((hasSum_monomialXi x).map Φ.toAddMonoidHom hΦ).unique h2
private def boundRadius {n : ℕ} {B : Type*} [NormedRing B] (b : Fin n → B) : ℝ :=
  (∑ j : Fin n, ‖b j‖) + 1
private theorem boundRadius_pos {n : ℕ} {B : Type*} [NormedRing B] (b : Fin n → B) :
    0 < boundRadius b :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
private theorem norm_le_boundRadius {n : ℕ} {B : Type*} [NormedRing B] (b : Fin n → B) (j : Fin n) :
    ‖b j‖ ≤ boundRadius b :=
  le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun i _ ↦ norm_nonneg (b i)) (Finset.mem_univ j)) zero_le_one
/-- Continuous $\mathbb{R}$-algebra homomorphism $\mathrm{Afr}_n^\infty \to B$ into a complete
normed algebra $B$ extending $\omega_j \mapsto b_j$ for arbitrary $b_1, \dots, b_n \in B$. -/
def evalBanachInfty {n : ℕ} {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (b : Fin n → B) : AfrInfty n →ₐ[ℝ] B :=
  (evalBanachXi (hξ := boundRadius_pos b) b (norm_le_boundRadius b)).comp
    (AfrInfty.toAfrXi (boundRadius b) (boundRadius_pos b))
@[simp] theorem evalBanachInfty_omegaInfty {n : ℕ} {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (b : Fin n → B) (j : Fin n) : evalBanachInfty b (omegaInfty n j) = b j :=
  evalBanachXi_omegaXi (hξ := boundRadius_pos b) b (norm_le_boundRadius b) j
theorem evalBanachInfty_afrToInfty {n : ℕ} {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (b : Fin n → B) :
    (evalBanachInfty b).comp (afrToInfty n) = FreeAlgebra.lift ℝ b := by
  apply FreeAlgebra.hom_ext; ext j
  simp only [Function.comp_apply, AlgHom.comp_apply, ← omegaAfr_def, afrToInfty_omegaAfr,
    evalBanachInfty_omegaInfty]
  rw [omegaAfr_def, FreeAlgebra.lift_ι_apply]
@[continuity, fun_prop]
theorem continuous_evalBanachInfty {n : ℕ} {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (b : Fin n → B) : Continuous (evalBanachInfty b) :=
  (continuous_evalBanachXi b (norm_le_boundRadius b)).comp
    (AfrInfty.continuous_toAfrXi (boundRadius b) (boundRadius_pos b))
theorem evalBanachInfty_unique {n : ℕ} {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {b : Fin n → B} {Φ : AfrInfty n →ₐ[ℝ] B} (hΦ : Continuous Φ)
    (hgen : ∀ j, Φ (omegaInfty n j) = b j) : Φ = evalBanachInfty b := by
  have hmon : ∀ (α : Word n) (c : ℝ), Φ (monomialInfty n α c) = c • wordProd b α := fun α c ↦ by
    have hsmul : monomialInfty n α c = c • afrToInfty n (monomialAfr α) :=
      AfrInfty.ext (by ext β; simp [coeff_monomial_eq_ite])
    rw [hsmul, map_smul, algHom_monomialAfr Φ (afrToInfty n) (by simpa using hgen)]
  ext x
  have h2 : HasSum (fun α : Word n ↦ Φ (monomialInfty n α (coeff α x.val)))
      (evalBanachInfty b x) := by
    simp_rw [hmon]; exact (summable_norm_evalTerm (norm_le_boundRadius b)
      (AfrInfty.toAfrXi (boundRadius b) (boundRadius_pos b) x)).of_norm.hasSum
  exact ((hasSum_monomialInfty x).map Φ.toAddMonoidHom hΦ).unique h2
/-- Specialization of `evalBanachXi` to operators $V \to_L V$ on a finite-dimensional normed
space $V$. -/
def evalOpXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : Fin n → (V →L[ℝ] V)) (hB : ∀ j, ‖B j‖ ≤ ξ) :
    AfrXi n ξ hξ →ₐ[ℝ] (V →L[ℝ] V) := evalBanachXi B hB
/-- Specialization of `evalBanachInfty` to operators $V \to_L V$ on a finite-dimensional normed
space $V$. -/
def evalOpInfty {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : Fin n → (V →L[ℝ] V)) :
    AfrInfty n →ₐ[ℝ] (V →L[ℝ] V) := evalBanachInfty B
/-- Proposition 2.1(a) (`pr:map`, `main.tex:881-883`): for operators $B_1, \dots, B_n$ on a
finite-dimensional normed space $V$, the homomorphism $\mathrm{Afr}_n \to \mathrm{End}(V)$ sending
$\omega_j \mapsto B_j$ extends uniquely by continuity to $\mathrm{Afr}_n^\infty \to
\mathrm{End}(V)$. -/
theorem proposition_2_1_a {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : Fin n → (V →L[ℝ] V)) :
    ∃! Φ : AfrInfty n →ₐ[ℝ] (V →L[ℝ] V),
      Continuous Φ ∧ Φ.comp (afrToInfty n) = FreeAlgebra.lift ℝ B := by
  refine ⟨evalOpInfty B, ⟨continuous_evalBanachInfty B, evalBanachInfty_afrToInfty B⟩, ?_⟩
  rintro Φ ⟨hΦ, hcomp⟩
  refine evalBanachInfty_unique hΦ fun j ↦ ?_
  have hj := DFunLike.congr_fun hcomp (omegaAfr n j)
  rwa [AlgHom.comp_apply, afrToInfty_omegaAfr, omegaAfr_def, FreeAlgebra.lift_ι_apply] at hj
/-- Proposition 2.1(b) (`pr:map`, `main.tex:887-889`): if $\|B_j\| \le \xi$ for all $j$, the
homomorphism $\mathrm{Afr}_n \to \mathrm{End}(V)$ sending $\omega_j \mapsto B_j$ extends uniquely
by continuity to a contractive homomorphism $\mathrm{Afr}_n^\xi \to \mathrm{End}(V)$. -/
theorem proposition_2_1_b {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (B : Fin n → (V →L[ℝ] V))
    (hB : ∀ j, ‖B j‖ ≤ ξ) :
    ∃! Φ : AfrXi n ξ hξ →ₐ[ℝ] (V →L[ℝ] V),
      Continuous Φ ∧ Φ.comp (afrToXi n ξ hξ) = FreeAlgebra.lift ℝ B ∧
        ∀ x : AfrXi n ξ hξ, ‖Φ x‖ ≤ ‖x‖ := by
  refine ⟨evalOpXi B hB,
    ⟨continuous_evalBanachXi B hB, evalBanachXi_afrToXi B hB,
      norm_evalBanachXi_le ContinuousLinearMap.norm_id_le B hB⟩, ?_⟩
  rintro Φ ⟨hΦ, hcomp, _⟩
  refine evalBanachXi_unique hB hΦ fun j ↦ ?_
  have hj := DFunLike.congr_fun hcomp (omegaAfr n j)
  rwa [AlgHom.comp_apply, afrToXi_omegaAfr, omegaAfr_def, FreeAlgebra.lift_ι_apply] at hj
/-! ### Lemma 2.2 (`l:continuity`): Joint continuity of $(t, x) \mapsto \mathcal{M}_t x$ -/
private theorem tendsto_tsum_pow_sub_mul_xi {n : ℕ} {X : Type*} [TopologicalSpace X]
    {x₀ : X} {τ : X → ℝ} (hτ : Continuous τ) {ξ M : ℝ} (hξ : 0 ≤ ξ)
    (hbound : ∀ᶠ p in 𝓝 x₀, |τ p| ≤ M) (ht₀ : |τ x₀| ≤ M)
    {y : AfrComplete n} (hy : y ∈ AfrXiSet n (ξ * M)) :
    Filter.Tendsto (fun p : X ↦ ∑' α : Word n,
        ξ ^ wordLength α * |τ p ^ wordLength α - τ x₀ ^ wordLength α| * |coeff α y|)
      (𝓝 x₀) (𝓝 0) := by
  suffices h : Filter.Tendsto (fun p : X ↦ ∑' α : Word n,
      ξ ^ wordLength α * |τ p ^ wordLength α - τ x₀ ^ wordLength α| * |coeff α y|)
      (𝓝 x₀) (𝓝 (∑' _α : Word n, (0 : ℝ))) by simpa using h
  refine tendsto_tsum_of_dominated_convergence (hy.mul_left 2) (fun α ↦ ?_) ?_
  · have hc : Continuous (fun p : X ↦
        ξ ^ wordLength α * |τ p ^ wordLength α - τ x₀ ^ wordLength α| * |coeff α y|) := by
      fun_prop
    simpa using hc.tendsto x₀
  · filter_upwards [hbound] with p hp α
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hξ _) (abs_nonneg _))
      (abs_nonneg _))]
    have habs : |τ p ^ wordLength α - τ x₀ ^ wordLength α| ≤ 2 * M ^ wordLength α := by
      calc |τ p ^ wordLength α - τ x₀ ^ wordLength α|
          ≤ |τ p| ^ wordLength α + |τ x₀| ^ wordLength α := by
            rw [← abs_pow, ← abs_pow]; exact abs_sub _ _
        _ ≤ M ^ wordLength α + M ^ wordLength α := add_le_add
            (pow_le_pow_left₀ (abs_nonneg _) hp _) (pow_le_pow_left₀ (abs_nonneg _) ht₀ _)
        _ = 2 * M ^ wordLength α := by ring
    calc ξ ^ wordLength α * |τ p ^ wordLength α - τ x₀ ^ wordLength α| * |coeff α y|
        ≤ ξ ^ wordLength α * (2 * M ^ wordLength α) * |coeff α y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (pow_nonneg hξ _))
            (abs_nonneg _)
      _ = 2 * ((ξ * M) ^ wordLength α * |coeff α y|) := by rw [mul_pow]; ring
/-- Lemma 2.2 (`l:continuity`, `main.tex:922-949`), Banach case: the map
$[0, 1] \times \mathrm{Afr}_n^\xi \to \mathrm{Afr}_n^\xi$, $(t, x) \mapsto \mathcal{M}_t x$ is
jointly continuous. -/
theorem continuous_dilationXi_Icc (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × AfrXi n ξ hξ ↦
      dilationXi p.1.1 (abs_le.mpr ⟨by linarith [p.1.2.1], p.1.2.2⟩) p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hdom := tendsto_tsum_pow_sub_mul_xi (x₀ := (t₀, x₀)) (M := 1)
    (continuous_subtype_val.comp continuous_fst) hξ.le
    (Filter.Eventually.of_forall fun p ↦ abs_le.mpr ⟨by
      simp only [Function.comp_apply]; linarith [p.1.2.1], p.1.2.2⟩)
    (abs_le.mpr ⟨by simp only [Function.comp_apply]; linarith [t₀.2.1], t₀.2.2⟩)
    (by simpa using x₀.summable)
  have hx : Filter.Tendsto (fun p : Set.Icc (0 : ℝ) 1 × AfrXi n ξ hξ ↦ ‖p.2 - x₀‖)
      (𝓝 (t₀, x₀)) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) 1 × AfrXi n ξ hξ ↦
      ‖p.2 - x₀‖).tendsto (t₀, x₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (by simpa using hx.add hdom)
  have ht : |p.1.1| ≤ 1 := abs_le.mpr ⟨by linarith [p.1.2.1], p.1.2.2⟩
  have ht₀ : |t₀.1| ≤ 1 := abs_le.mpr ⟨by linarith [t₀.2.1], t₀.2.2⟩
  calc ‖dilationXi p.1.1 ht p.2 - dilationXi t₀.1 ht₀ x₀‖
      = ‖dilationXi p.1.1 ht (p.2 - x₀) + (dilationXi p.1.1 ht x₀ - dilationXi t₀.1 ht₀ x₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖dilationXi p.1.1 ht (p.2 - x₀)‖ + ‖dilationXi p.1.1 ht x₀ - dilationXi t₀.1 ht₀ x₀‖ :=
        norm_add_le _ _
    _ ≤ ‖p.2 - x₀‖ + ∑' α : Word n,
        ξ ^ wordLength α * |p.1.1 ^ wordLength α - t₀.1 ^ wordLength α| * |coeff α x₀.val| := by
        refine add_le_add (norm_dilationXi_le p.1.1 ht (p.2 - x₀)) (le_of_eq ?_)
        rw [AfrXi.norm_def, xiNorm]; congr 1; funext α
        rw [AfrXi.val_sub, coeff_sub, val_dilationXi, val_dilationXi, coeff_dilation,
          coeff_dilation, ← sub_mul, abs_mul]; ring
/-- Joint continuity of $(t, x) \mapsto \mathcal{M}_t x$ on all of
$\mathbb{R} \times \mathrm{Afr}_n^\infty$. -/
theorem continuous_dilationInfty (n : ℕ) :
    Continuous (fun p : ℝ × AfrInfty n ↦ dilationInfty p.1 p.2) := by
  rw [AfrInfty.continuous_iff_forall_toSeq]; intro k
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let ξ : ℝ := (k : ℝ) + 1; have hξ : 0 < ξ := by positivity
  let R : ℝ := ξ * (|t₀| + 2); have hR : 0 < R := by positivity
  have hx : Filter.Tendsto (fun p : ℝ × AfrInfty n ↦ ‖AfrInfty.toAfrXi R hR (p.2 - x₀)‖)
      (𝓝 (t₀, x₀)) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun p : ℝ × AfrInfty n ↦
      ‖AfrInfty.toAfrXi R hR (p.2 - x₀)‖).tendsto (t₀, x₀)
  have hnhds : ∀ᶠ p : ℝ × AfrInfty n in 𝓝 (t₀, x₀), |p.1| ≤ |t₀| + 2 := by
    have hlt : {p : ℝ × AfrInfty n | |p.1 - t₀| < 1} ∈ 𝓝 (t₀, x₀) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [hlt] with p hp
    have h1 : |p.1| ≤ |p.1 - t₀| + |t₀| := by simpa using abs_add_le (p.1 - t₀) t₀
    linarith
  have hdom := tendsto_tsum_pow_sub_mul_xi (x₀ := (t₀, x₀)) (M := |t₀| + 2)
    continuous_fst hξ.le hnhds (by linarith) (x₀.mem_xi hR)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hx.add hdom)
  filter_upwards [hnhds] with p hp
  have hterm1 : ‖AfrInfty.toAfrXi ξ hξ (dilationInfty p.1 (p.2 - x₀))‖ ≤
      ‖AfrInfty.toAfrXi R hR (p.2 - x₀)‖ :=
    (AfrInfty.toAfrXi ξ hξ (dilationInfty p.1 (p.2 - x₀))).summable.tsum_le_tsum (fun α ↦ by
      rw [AfrInfty.val_toAfrXi, val_dilationInfty, coeff_dilation, abs_mul, abs_pow,
        AfrInfty.val_toAfrXi, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hp _) (pow_nonneg hξ.le _)) (abs_nonneg _))
      (AfrInfty.toAfrXi R hR (p.2 - x₀)).summable
  have hterm2 : ‖AfrInfty.toAfrXi ξ hξ (dilationInfty p.1 x₀) -
      AfrInfty.toAfrXi ξ hξ (dilationInfty t₀ x₀)‖ =
      ∑' α : Word n, ξ ^ wordLength α * |p.1 ^ wordLength α - t₀ ^ wordLength α| *
        |coeff α x₀.val| := by
    rw [AfrXi.norm_def, xiNorm]; congr 1; funext α
    rw [AfrXi.val_sub, coeff_sub, AfrInfty.val_toAfrXi, AfrInfty.val_toAfrXi,
      val_dilationInfty, val_dilationInfty, coeff_dilation, coeff_dilation, ← sub_mul, abs_mul,
      mul_assoc]
  calc ‖AfrInfty.toAfrXi ξ hξ (dilationInfty p.1 p.2) -
        AfrInfty.toAfrXi ξ hξ (dilationInfty t₀ x₀)‖
      = ‖AfrInfty.toAfrXi ξ hξ (dilationInfty p.1 (p.2 - x₀)) +
          (AfrInfty.toAfrXi ξ hξ (dilationInfty p.1 x₀) -
            AfrInfty.toAfrXi ξ hξ (dilationInfty t₀ x₀))‖ := by
        rw [map_sub, map_sub]; abel_nf
    _ ≤ ‖AfrInfty.toAfrXi ξ hξ (dilationInfty p.1 (p.2 - x₀))‖ +
          ‖AfrInfty.toAfrXi ξ hξ (dilationInfty p.1 x₀) -
            AfrInfty.toAfrXi ξ hξ (dilationInfty t₀ x₀)‖ := norm_add_le _ _
    _ ≤ ‖AfrInfty.toAfrXi R hR (p.2 - x₀)‖ +
          ∑' α : Word n, ξ ^ wordLength α * |p.1 ^ wordLength α - t₀ ^ wordLength α| *
            |coeff α x₀.val| := by rw [hterm2]; exact add_le_add_left hterm1 _
/-- Lemma 2.2 (`l:continuity`, `main.tex:922-949`), Fréchet case: the map
$[0, 1] \times \mathrm{Afr}_n^\infty \to \mathrm{Afr}_n^\infty$, $(t, x) \mapsto \mathcal{M}_t x$
is jointly continuous. -/
theorem continuous_dilationInfty_Icc (n : ℕ) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × AfrInfty n ↦ dilationInfty p.1.1 p.2) :=
  (continuous_dilationInfty n).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end Papers.arxiv_2411_11184
