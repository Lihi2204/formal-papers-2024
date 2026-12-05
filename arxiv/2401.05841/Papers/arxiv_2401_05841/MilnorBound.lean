module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2401_05841.WeakBezout
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.ConnectedComponents

/-!
# Milnor's Zero-Set Connected Component Bound (`arXiv:2401.05841`)

This module proves Milnor's classical `b₀` upper bound for real algebraic varieties unconditionally
under standard Lean axioms, combining Weak Bézout (`WeakBezout.lean`) with the Morse–Sard theorem
(`TauCeti.Analysis.Calculus.Sard.OutermostStratum`), Lagrange multipliers via the 2D inverse
function theorem, and semialgebraic finiteness (`TauCeti.Geometry.RealAlgebraic.Semialgebraic`):

## Main results

* `card_components_zeroSet_le`: for any finite family `R : Fin M → MvPolynomial (Fin s) ℝ` of
  polynomials of total degree `≤ d` (`s ≥ 1`, `d ≥ 1`), the real zero set
  `{x : Fin s → ℝ | ∀ a, eval x (R a) = 0}` has finitely many connected components, and at most
  `2 * d * (2 * d - 1) ^ (s - 1)` of them.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators ContDiff Topology
open Set Filter MeasureTheory

/-- Lagrange-multiplier criticality: at a local minimum `x` of `x ↦ x 0 + ∑_{j>0} a j * x j`
subject to `g x = c` inside an open set `W`, if `∇g(x) ≠ 0`, then `∂₀ g(x) ≠ 0` and
`∂_{j+1} g(x) = a j * ∂₀ g(x)`. -/
private theorem lagrange_min_on_levelSet {s : ℕ} (hs : 2 ≤ s)
    (g : MvPolynomial (Fin s) ℝ) (c : ℝ) (a : Fin (s - 1) → ℝ)
    {W : Set (Fin s → ℝ)} (hW : IsOpen W) {x : Fin s → ℝ} (hxW : x ∈ W)
    (hgc : MvPolynomial.eval x g = c)
    (hmin : ∀ y ∈ W, MvPolynomial.eval y g = c →
      x ⟨0, by omega⟩ + ∑ j : Fin (s - 1), a j * x ⟨j.val + 1, by omega⟩ ≤
      y ⟨0, by omega⟩ + ∑ j : Fin (s - 1), a j * y ⟨j.val + 1, by omega⟩)
    (hgrad : ∃ k : Fin s, MvPolynomial.eval x (MvPolynomial.pderiv k g) ≠ 0) :
    MvPolynomial.eval x (MvPolynomial.pderiv ⟨0, by omega⟩ g) ≠ 0 ∧
      ∀ j : Fin (s - 1),
        MvPolynomial.eval x (MvPolynomial.pderiv ⟨j.val + 1, by omega⟩ g) =
          a j * MvPolynomial.eval x (MvPolynomial.pderiv ⟨0, by omega⟩ g) := by
  let G : (Fin s → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y g
  let L : (Fin s → ℝ) → ℝ := fun y ↦
    y ⟨0, by omega⟩ + ∑ j : Fin (s - 1), a j * y ⟨j.val + 1, by omega⟩
  let dG : Fin s → ℝ := fun k ↦ MvPolynomial.eval x (MvPolynomial.pderiv k g)
  let dL : Fin s → ℝ := fun k ↦
    if h : k.val = 0 then 1 else a ⟨k.val - 1, by omega⟩
  have hL_eq : ∀ y : Fin s → ℝ, L y = ∑ k : Fin s, dL k * y k := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin s))]
    simp only [L, dL, ↓reduceDIte, one_mul]
    congr 1
    refine Finset.sum_bij (fun (j : Fin (s - 1)) _ ↦ (⟨j.val + 1, by omega⟩ : Fin s))
      (fun j _ ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun k hk ↦ by
        have hk0 : k.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
      (fun j _ ↦ by simp)
  obtain ⟨k₀, hk₀⟩ := hgrad
  have hker : ∀ v : Fin s → ℝ, (∑ k : Fin s, dG k * v k) = 0 → (∑ k : Fin s, dL k * v k) = 0 := by
    intro v hv
    let e₀ : Fin s → ℝ := Pi.single k₀ 1
    let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, G (x + p.1 • v + p.2 • e₀))
    have hψ_smooth : ContDiff ℝ ∞ ψ := by
      refine contDiff_fst.prodMk ((contDiff_mvPolynomial_eval g).comp ?_)
      exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
        (contDiff_snd.smul contDiff_const)
    have hG_der : HasFDerivAt G
        (∑ k : Fin s, dG k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) k) x :=
      hasFDerivAt_mvPolynomial_eval g x
    let lin : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((dG k₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hψ_der : HasFDerivAt ψ lin (0, 0) := by
      refine hasFDerivAt_fst.prodMk ?_
      have harg : HasFDerivAt (fun p : ℝ × ℝ ↦ x + p.1 • v + p.2 • e₀)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₀) (0, 0) := by
        have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 • v)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) (0, 0) :=
          hasFDerivAt_fst.smul_const v
        have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 • e₀)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₀) (0, 0) :=
          hasFDerivAt_snd.smul_const e₀
        simpa using ((hasFDerivAt_const x (0, 0)).add h1).add h2
      have hcomp := (by simpa using hG_der : HasFDerivAt G _ (x + (0 : ℝ) • v + (0 : ℝ) • e₀)).comp
        (0, 0) harg
      change HasFDerivAt (G ∘ fun p : ℝ × ℝ ↦ x + p.1 • v + p.2 • e₀) _ (0, 0)
      convert hcomp using 1
      refine ContinuousLinearMap.ext fun ⟨t, u⟩ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, sum_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Pi.add_apply, Pi.smul_apply, e₀, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin s, dG k * (t * v k) = 0 := by
        calc ∑ k : Fin s, dG k * (t * v k) = t * ∑ k : Fin s, dG k * v k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hv, mul_zero]
      have h2 : ∑ k : Fin s, dG k * (u * if k = k₀ then 1 else 0) = dG k₀ * u := by
        rw [Finset.sum_eq_single k₀]
        · simp [mul_comm]
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rw [h1, zero_add, h2]
    have hlin_bij : Function.Bijective lin := by
      constructor
      · intro p₁ p₂ hp
        have h1 : p₁.1 = p₂.1 := by simpa [lin] using congrArg Prod.fst hp
        have h2 : dG k₀ * p₁.2 = dG k₀ * p₂.2 := by simpa [lin] using congrArg Prod.snd hp
        exact Prod.ext h1 (mul_left_cancel₀ hk₀ h2)
      · intro q
        refine ⟨(q.1, (dG k₀)⁻¹ * q.2), Prod.ext rfl ?_⟩
        simp only [lin, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
          smul_apply, smul_eq_mul]
        exact mul_inv_cancel_left₀ hk₀ q.2
    let elin : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearEquiv.ofBijective lin
        (LinearMap.ker_eq_bot.mpr hlin_bij.1) (LinearMap.range_eq_top.mpr hlin_bij.2)
    have hstr : HasStrictFDerivAt ψ (elin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) :=
      hψ_smooth.contDiffAt.hasStrictFDerivAt hψ_der (by simp)
    let φ := hstr.toOpenPartialHomeomorph ψ
    have hψ0 : ψ (0, 0) = (0, c) := by simp [ψ, G, hgc]
    have htgt : ((0 : ℝ), c) ∈ φ.target := by
      rw [← hψ0]; exact hstr.image_mem_toOpenPartialHomeomorph_target
    have hinv0 : φ.symm (0, c) = (0, 0) := by
      rw [← hψ0]; exact hstr.localInverse_apply_image
    let u : ℝ → ℝ := fun t ↦ (φ.symm (t, c)).2
    have hφ_inv_der : HasFDerivAt φ.symm (elin.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, c) := by
      rw [← hψ0]; exact hstr.to_localInverse.hasFDerivAt
    have hu_der : HasDerivAt u 0 0 := by
      have h1 : HasFDerivAt (fun t : ℝ ↦ φ.symm (t, c))
          ((elin.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prod 0)) (0 : ℝ) :=
        hφ_inv_der.comp (0 : ℝ) ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const c (0 : ℝ)))
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (0 : ℝ) h1).hasDerivAt
      change HasDerivAt ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ fun t : ℝ ↦ φ.symm (t, c)) 0 0
      convert h2 using 1
      have : elin (1, 0) = (1, 0) := by simp [elin, lin]
      have hsym : elin.symm (1, 0) = (1, 0) := by
        apply elin.injective; rw [elin.apply_symm_apply, this]
      simp [hsym]
    let γ : ℝ → Fin s → ℝ := fun t ↦ x + t • v + u t • e₀
    have hγ0 : γ 0 = x := by
      have hu0 : u 0 = 0 := congrArg Prod.snd hinv0
      simp [γ, hu0]
    have hγ_cont : ContinuousAt γ 0 := by
      have hu_cont : ContinuousAt u 0 := hu_der.continuousAt
      exact (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
        (hu_cont.smul continuousAt_const)
    have hev_tgt : ∀ᶠ t in 𝓝 (0 : ℝ), (t, c) ∈ φ.target :=
      (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (φ.open_target.mem_nhds htgt)
    have hev_W : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ W :=
      hγ_cont.preimage_mem_nhds (by rw [hγ0]; exact hW.mem_nhds hxW)
    have hmin_t : IsLocalMin (fun t ↦ L (γ t)) 0 := by
      filter_upwards [hev_tgt, hev_W] with t ht_tgt ht_W
      have hψt : ψ (φ.symm (t, c)) = (t, c) := φ.right_inv ht_tgt
      have ht1 : (φ.symm (t, c)).1 = t := congrArg Prod.fst hψt
      have hGt : G (γ t) = c := by
        have h2 := congrArg Prod.snd hψt
        simpa [ψ, γ, u, ht1] using h2
      rw [hγ0]
      exact hmin (γ t) ht_W hGt
    have hLγ_der : HasDerivAt (fun t ↦ L (γ t)) (∑ k : Fin s, dL k * v k) 0 := by
      have heq : (fun t ↦ L (γ t)) = fun t ↦
          L x + t * (∑ k : Fin s, dL k * v k) + u t * dL k₀ := by
        funext t
        rw [hL_eq (γ t), hL_eq x]
        simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          e₀, Pi.single_apply]
        have h1 : ∑ k : Fin s, dL k * (t * v k) = t * ∑ k : Fin s, dL k * v k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑ k : Fin s, dL k * (u t * if k = k₀ then 1 else 0) = u t * dL k₀ := by
          rw [Finset.sum_eq_single k₀]
          · simp; ring
          · intro k _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        rw [h1, h2]
      rw [heq]
      have hd1 : HasDerivAt (fun t : ℝ ↦ L x + t * (∑ k : Fin s, dL k * v k))
          (0 + 1 * (∑ k : Fin s, dL k * v k)) 0 :=
        (hasDerivAt_const (0 : ℝ) (L x)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (∑ k : Fin s, dL k * v k))
      have hd2 : HasDerivAt (fun t : ℝ ↦ u t * dL k₀) (0 * dL k₀) 0 := hu_der.mul_const (dL k₀)
      have hadd := hd1.add hd2
      convert hadd using 1
      ring
    exact hmin_t.hasDerivAt_eq_zero hLγ_der
  have hprop : ∀ k : Fin s, dL k * dG k₀ = dL k₀ * dG k := by
    intro k
    let v : Fin s → ℝ := dG k₀ • Pi.single k 1 - dG k • Pi.single k₀ 1
    have hv : ∑ i : Fin s, dG i * v i = 0 := by
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp [Finset.sum_ite_eq', mul_comm]
    have hl := hker v hv
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero] at hl
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hl
    linarith
  have hdG0 : dG ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have h1 := hprop ⟨0, by omega⟩
    simp only [dL, ↓reduceDIte, one_mul, h0, mul_zero] at h1
    exact hk₀ h1
  refine ⟨hdG0, fun j ↦ ?_⟩
  have h1 := hprop ⟨0, by omega⟩
  have h2 := hprop ⟨j.val + 1, by omega⟩
  simp only [dL, ↓reduceDIte, show j.val + 1 ≠ 0 by omega, Nat.add_sub_cancel, one_mul] at h1 h2
  have hmul : dG ⟨j.val + 1, by omega⟩ * dG k₀ = a j * dG ⟨0, by omega⟩ * dG k₀ := by
    calc dG ⟨j.val + 1, by omega⟩ * dG k₀
        = dG ⟨j.val + 1, by omega⟩ * (dL k₀ * dG ⟨0, by omega⟩) := by rw [← h1]
      _ = (dL k₀ * dG ⟨j.val + 1, by omega⟩) * dG ⟨0, by omega⟩ := by ring
      _ = (a j * dG k₀) * dG ⟨0, by omega⟩ := by rw [← h2]
      _ = a j * dG ⟨0, by omega⟩ * dG k₀ := by ring
  exact mul_right_cancel₀ hk₀ hmul

/-- **Milnor's Zero-Set `b₀` Bound**: the real zero set `{x : Fin s → ℝ | ∀ a, eval x (R a) = 0}`
of a finite family of polynomials of degree `≤ d` (`s ≥ 1`, `d ≥ 1`) has at most
`2 * d * (2 * d - 1) ^ (s - 1)` connected components. -/
theorem card_components_zeroSet_le {s M d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (R : Fin M → MvPolynomial (Fin s) ℝ) (hdeg : ∀ a, (R a).totalDegree ≤ d) :
    let H : Set (Fin s → ℝ) := {x | ∀ a, MvPolynomial.eval x (R a) = 0}
    (connectedComponentIn H '' H).Finite ∧
      (connectedComponentIn H '' H).ncard ≤ 2 * d * (2 * d - 1) ^ (s - 1) := by
  intro H
  have hH_sa : TauCeti.IsSemialgebraic H := by
    have heq : H = ⋂ a : Fin M, {x | MvPolynomial.eval x (R a) = 0} := by
      ext x; simp [H]
    rw [heq]
    exact TauCeti.IsSemialgebraic.iInter fun a ↦ by
      simpa using TauCeti.isSemialgebraic_eval_eq (R a) 0
  have hfin : (connectedComponentIn H '' H).Finite := hH_sa.finite_image_connectedComponentIn
  refine ⟨hfin, ?_⟩
  set K := (connectedComponentIn H '' H).ncard
  by_cases hK1 : K ≤ 1
  · have hge1 : 1 ≤ 2 * d * (2 * d - 1) ^ (s - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact hK1.trans hge1
  have hK2 : 2 ≤ K := by omega
  have hcardK : hfin.toFinset.card = K := (Set.ncard_eq_toFinset_card _ hfin).symm
  let eK : Fin K ≃ hfin.toFinset := (Fintype.equivFinOfCardEq (by simp [hcardK])).symm
  let C : Fin K → Set (Fin s → ℝ) := fun r ↦ (eK r).1
  have hC_mem : ∀ r, C r ∈ connectedComponentIn H '' H := fun r ↦ hfin.mem_toFinset.mp (eK r).2
  have hC_inj : Function.Injective C := fun r₁ r₂ h ↦ eK.injective (Subtype.ext h)
  have hH_closed : IsClosed H := by
    have heq : H = ⋂ a : Fin M, (fun x ↦ MvPolynomial.eval x (R a)) ⁻¹' {0} := by
      ext x; simp [H]
    rw [heq]
    exact isClosed_iInter fun a ↦
      isClosed_singleton.preimage (contDiff_mvPolynomial_eval _).continuous
  have hC_closed : ∀ r, IsClosed (C r) := by
    intro r
    obtain ⟨x, -, hx⟩ := hC_mem r
    rw [← hx]
    exact hH_closed.connectedComponentIn
  have hC_sub : ∀ r, C r ⊆ H := by
    intro r
    obtain ⟨x, -, hx⟩ := hC_mem r
    rw [← hx]
    exact connectedComponentIn_subset H x
  have hC_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (C r₁) (C r₂) := by
    intro r₁ r₂ hne
    obtain ⟨x₁, -, h1⟩ := hC_mem r₁
    obtain ⟨x₂, -, h2⟩ := hC_mem r₂
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [← h1] at hy₁; rw [← h2] at hy₂
    have heq : connectedComponentIn H x₁ = connectedComponentIn H x₂ :=
      (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm
    exact hne (hC_inj (h1.symm.trans (heq.trans h2)))
  have hH_eq_union : H = ⋃ r : Fin K, C r := by
    ext x
    constructor
    · intro hx
      have hmem : connectedComponentIn H x ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩
      let r : Fin K := eK.symm ⟨connectedComponentIn H x, hmem⟩
      refine Set.mem_iUnion.mpr ⟨r, ?_⟩
      have hr : C r = connectedComponentIn H x := by simp [C, r]
      rw [hr]
      exact mem_connectedComponentIn hx
    · intro hx
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
      exact hC_sub r hr
  have hH_sdiff_closed : ∀ r : Fin K, IsClosed (H \ C r) := by
    intro r
    have heq : H \ C r = ⋃ r' ∈ (Finset.univ.erase r), C r' := by
      ext x
      simp only [Set.mem_sdiff, hH_eq_union, mem_iUnion, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨⟨r', hr'⟩, hnr⟩
        exact ⟨r', fun h ↦ hnr (h ▸ hr'), hr'⟩
      · rintro ⟨r', hne, hr'⟩
        exact ⟨⟨r', hr'⟩, fun h ↦ Set.disjoint_left.mp (hC_disj r' r hne) hr' h⟩
    rw [heq]
    exact isClosed_biUnion_finset fun r' _ ↦ hC_closed r'
  have hC_ne : ∀ r, (C r).Nonempty := by
    intro r
    obtain ⟨x, hx, h1⟩ := hC_mem r
    exact ⟨x, h1 ▸ mem_connectedComponentIn hx⟩
  choose p hp_mem using hC_ne
  let normSet : Finset ℝ := Finset.univ.image fun r : Fin K ↦ ‖p r‖
  have hnormSet_ne : normSet.Nonempty :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image _
  let R₀ : ℝ := 2 * ((s : ℝ) + 1) * normSet.max' hnormSet_ne + 2 * ((s : ℝ) + 1)
  have hR₀_pos : 0 < R₀ := by
    have h0 : 0 ≤ normSet.max' hnormSet_ne :=
      le_trans (norm_nonneg (p ⟨0, by omega⟩))
        (Finset.le_max' normSet ‖p ⟨0, by omega⟩‖
          (Finset.mem_image_of_mem (fun r : Fin K ↦ ‖p r‖) (Finset.mem_univ _)))
    have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    dsimp only [R₀]; nlinarith
  have hp_norm_small : ∀ r : Fin K, ((s : ℝ) + 1) * ‖p r‖ < R₀ / 2 := by
    intro r
    have hle : ‖p r‖ ≤ normSet.max' hnormSet_ne :=
      Finset.le_max' normSet ‖p r‖
        (Finset.mem_image_of_mem (fun r : Fin K ↦ ‖p r‖) (Finset.mem_univ r))
    have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    dsimp only [R₀]; nlinarith
  have hp_norm : ∀ r : Fin K, ‖p r‖ < R₀ / 2 := by
    intro r
    have h1 := hp_norm_small r
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    nlinarith [norm_nonneg (p r)]
  let W : Fin K → Set (Fin s → ℝ) := fun r ↦
    Metric.ball 0 R₀ ∩ {x | Metric.infDist x (C r) < Metric.infDist x (H \ C r)}
  have hW_open : ∀ r, IsOpen (W r) := fun r ↦
    Metric.isOpen_ball.inter (isOpen_lt (Metric.continuous_infDist_pt _)
      (Metric.continuous_infDist_pt _))
  have hH_sdiff_ne : ∀ r, (H \ C r).Nonempty := by
    intro r
    let r' : Fin K := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : r' ≠ r := by
      intro h
      have hval := congrArg Fin.val h
      by_cases hr0 : r.val = 0
      · simp [r', hr0] at hval
      · simp [r', hr0] at hval; exact hr0 hval.symm
    exact ⟨p r', hC_sub r' (hp_mem r'), fun h ↦ Set.disjoint_left.mp (hC_disj r' r hne)
      (hp_mem r') h⟩
  have hp_in_W : ∀ r, p r ∈ W r := by
    intro r
    refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [hp_norm r], ?_⟩
    change Metric.infDist (p r) (C r) < Metric.infDist (p r) (H \ C r)
    rw [Metric.infDist_zero_of_mem (hp_mem r)]
    exact ((hH_sdiff_closed r).notMem_iff_infDist_pos (hH_sdiff_ne r)).mp fun h ↦ h.2 (hp_mem r)
  have hW_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (W r₁) (W r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : Metric.infDist x (H \ C r₁) ≤ Metric.infDist x (C r₂) :=
      Metric.infDist_le_infDist_of_subset (fun y hy ↦ ⟨hC_sub r₂ hy,
        fun h ↦ Set.disjoint_left.mp (hC_disj r₂ r₁ hne.symm) hy h⟩) ⟨p r₂, hp_mem r₂⟩
    have h2 : Metric.infDist x (H \ C r₂) ≤ Metric.infDist x (C r₁) :=
      Metric.infDist_le_infDist_of_subset (fun y hy ↦ ⟨hC_sub r₁ hy,
        fun h ↦ Set.disjoint_left.mp (hC_disj r₁ r₂ hne) hy h⟩) ⟨p r₁, hp_mem r₁⟩
    have hlt1 : Metric.infDist x (C r₁) < Metric.infDist x (H \ C r₁) := hx₁.2
    have hlt2 : Metric.infDist x (C r₂) < Metric.infDist x (H \ C r₂) := hx₂.2
    linarith
  let g : MvPolynomial (Fin s) ℝ := ∑ a : Fin M, (R a) ^ 2
  have hg_deg : g.totalDegree ≤ 2 * d := by
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ ↦ ?_
    calc ((R a) ^ 2).totalDegree ≤ 2 * (R a).totalDegree := by
          rw [sq]; exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 (hdeg a)
  have hg_nonneg : ∀ x, 0 ≤ MvPolynomial.eval x g := fun x ↦ by
    simp only [g, map_sum, map_pow]
    exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have hg_zero_iff : ∀ x, MvPolynomial.eval x g = 0 ↔ x ∈ H := by
    intro x
    simp only [g, map_sum, map_pow, H, mem_ofPred_eq]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg _)]
    simp
  let S_near : Set (Fin s → ℝ) := (⋃ r : Fin K, frontier (W r)) ∩ Metric.closedBall 0 (3 * R₀ / 4)
  have hS_near_comp : IsCompact S_near :=
    (isCompact_closedBall 0 (3 * R₀ / 4)).of_isClosed_subset
      ((isClosed_iUnion_of_finite fun r ↦ isClosed_frontier).inter Metric.isClosed_closedBall)
      Set.inter_subset_right
  have hS_near_disj : ∀ x ∈ S_near, 0 < MvPolynomial.eval x g := by
    intro x ⟨hxfr, hxn⟩
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hxfr
    have hx_ball : x ∈ Metric.ball (0 : Fin s → ℝ) R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hxn
      rw [Metric.mem_ball, dist_zero_right]; linarith
    refine lt_of_le_of_ne (hg_nonneg x) fun h0 ↦ ?_
    have hxH : x ∈ H := (hg_zero_iff x).mp h0.symm
    by_cases hxC : x ∈ C r
    · have hxW : x ∈ W r := by
        refine ⟨hx_ball, ?_⟩
        change Metric.infDist x (C r) < Metric.infDist x (H \ C r)
        rw [Metric.infDist_zero_of_mem hxC]
        exact ((hH_sdiff_closed r).notMem_iff_infDist_pos (hH_sdiff_ne r)).mp fun h ↦ h.2 hxC
      have hnot_int := hr.2
      rw [(hW_open r).interior_eq] at hnot_int
      exact hnot_int hxW
    · have hpos : 0 < Metric.infDist x (C r) :=
        ((hC_closed r).notMem_iff_infDist_pos ⟨p r, hp_mem r⟩).mp hxC
      have hUopen : IsOpen {y | Metric.infDist y (H \ C r) < Metric.infDist y (C r)} :=
        isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
      have hxU : x ∈ {y | Metric.infDist y (H \ C r) < Metric.infDist y (C r)} := by
        change Metric.infDist x (H \ C r) < Metric.infDist x (C r)
        rwa [Metric.infDist_zero_of_mem (show x ∈ H \ C r from ⟨hxH, hxC⟩)]
      have hdisj_U : Disjoint {y | Metric.infDist y (H \ C r) < Metric.infDist y (C r)} (W r) := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        have h1 : Metric.infDist y (H \ C r) < Metric.infDist y (C r) := hy1
        have h2 : Metric.infDist y (C r) < Metric.infDist y (H \ C r) := hy2.2
        linarith
      exact Set.disjoint_left.mp (hdisj_U.closure_right hUopen) hxU hr.1
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ x ∈ S_near, m ≤ MvPolynomial.eval x g := by
    by_cases hne : S_near.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hS_near_comp.exists_isMinOn hne
        (contDiff_mvPolynomial_eval g).continuous.continuousOn
      exact ⟨MvPolynomial.eval x₀ g, hS_near_disj x₀ hx₀, fun x hx ↦ hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  let ε : ℝ := min 1 (m / (2 * R₀ ^ 2))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_bound : ε * R₀ ^ 2 < m := by
    have h1 : ε ≤ m / (2 * R₀ ^ 2) := min_le_right _ _
    have h2 : ε * (2 * R₀ ^ 2) ≤ m := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [sq_pos_of_pos hR₀_pos]
  let fε : MvPolynomial (Fin s) ℝ :=
    g + MvPolynomial.C ε * ∑ j : Fin s, (MvPolynomial.X j) ^ 2
  have hfε_deg : fε.totalDegree ≤ 2 * d := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hg_deg ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    calc ((MvPolynomial.X j : MvPolynomial (Fin s) ℝ) ^ 2).totalDegree
        ≤ 2 * (MvPolynomial.X j : MvPolynomial (Fin s) ℝ).totalDegree := by
          rw [sq]; exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      _ ≤ 2 * d := by rw [MvPolynomial.totalDegree_X]; omega
  have hsum_ge_sq : ∀ x : Fin s → ℝ, ‖x‖ ^ 2 ≤ ∑ j : Fin s, (x j) ^ 2 := by
    intro x
    have hle : ‖x‖ ≤ √(∑ j : Fin s, (x j) ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      calc ‖x j‖ = √((x j) ^ 2) := by rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
        _ ≤ √(∑ i : Fin s, (x i) ^ 2) := Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j))
    calc ‖x‖ ^ 2 ≤ (√(∑ j : Fin s, (x j) ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
      _ = ∑ j : Fin s, (x j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_le_sq : ∀ x : Fin s → ℝ, ∑ j : Fin s, (x j) ^ 2 ≤ (s : ℝ) * ‖x‖ ^ 2 := by
    intro x
    calc ∑ j : Fin s, (x j) ^ 2
        ≤ ∑ _j : Fin s, ‖x‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have := norm_le_pi_norm x j
            rw [Real.norm_eq_abs] at this
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (s : ℝ) * ‖x‖ ^ 2 := by simp
  let c_lo : ℝ := ε * (R₀ / 2) ^ 2
  let c_hi : ℝ := ε * (3 * R₀ / 4) ^ 2
  have hclo_lt_chi : c_lo < c_hi := by
    dsimp only [c_lo, c_hi]; nlinarith [sq_pos_of_pos hR₀_pos]
  have hfε_at_p : ∀ r : Fin K, MvPolynomial.eval (p r) fε < c_lo := by
    intro r
    have hgp : MvPolynomial.eval (p r) g = 0 := (hg_zero_iff (p r)).mpr (hC_sub r (hp_mem r))
    have hsum_p : ∑ j : Fin s, (p r j) ^ 2 < (R₀ / 2) ^ 2 := by
      have h1 := hsum_le_sq (p r)
      have h2 := hp_norm_small r
      have hsq : (((s : ℝ) + 1) * ‖p r‖) ^ 2 < (R₀ / 2) ^ 2 :=
        pow_lt_pow_left₀ h2 (by positivity) (by decide)
      have hs_le : (s : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) s]
      have h3 : (s : ℝ) * ‖p r‖ ^ 2 ≤ (((s : ℝ) + 1) * ‖p r‖) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs_le (sq_nonneg _)
      linarith
    simp only [fε, map_add, map_mul, MvPolynomial.eval_C, map_sum, map_pow, MvPolynomial.eval_X,
      hgp, zero_add, c_lo]
    exact mul_lt_mul_of_pos_left hsum_p hε_pos
  have hfε_on_fr : ∀ r : Fin K, ∀ x ∈ frontier (W r), c_hi ≤ MvPolynomial.eval x fε := by
    intro r x hx
    simp only [fε, map_add, map_mul, MvPolynomial.eval_C, map_sum, map_pow, MvPolynomial.eval_X]
    by_cases hfar : 3 * R₀ / 4 ≤ ‖x‖
    · have h1 : (3 * R₀ / 4) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hfar 2
      have h2 := hsum_ge_sq x
      have h3 : c_hi ≤ ε * ∑ j : Fin s, (x j) ^ 2 := by
        dsimp only [c_hi]; nlinarith
      linarith [hg_nonneg x]
    · push Not at hfar
      have hx_near : x ∈ S_near := ⟨Set.mem_iUnion.mpr ⟨r, hx⟩, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hfar.le⟩
      have hgm : m ≤ MvPolynomial.eval x g := hm_le x hx_near
      have hchi_le : c_hi ≤ m := by
        dsimp only [c_hi]; nlinarith [sq_pos_of_pos hR₀_pos]
      have hsum_nn : 0 ≤ ε * ∑ j : Fin s, (x j) ^ 2 :=
        mul_nonneg hε_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
  have hlevel_nonempty : ∀ (c : ℝ), c_lo < c → c < c_hi →
      ∀ r : Fin K, ∃ x ∈ W r, MvPolynomial.eval x fε = c := by
    intro c hc1 hc2 r
    let v : Fin s → ℝ := fun _ ↦ 2 * R₀
    let γ : ℝ → Fin s → ℝ := fun t ↦ p r + t • v
    have hγ0 : γ 0 ∈ W r := by simpa [γ] using hp_in_W r
    have hγ1 : γ 1 ∉ W r := by
      intro hmem
      have hlt : ‖p r + v‖ < R₀ := by
        simpa [Metric.mem_ball, dist_zero_right, γ] using hmem.1
      have hvnorm : ‖v‖ = 2 * R₀ := by
        have hle : ‖v‖ ≤ 2 * R₀ := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro j; simp [v, Real.norm_eq_abs, abs_of_pos hR₀_pos]
        have hge : 2 * R₀ ≤ ‖v‖ := by
          have := norm_le_pi_norm v ⟨0, hs⟩
          simpa [v, Real.norm_eq_abs, abs_of_pos hR₀_pos] using this
        exact le_antisymm hle hge
      have htri := norm_sub_norm_le v (-(p r))
      simp only [sub_neg_eq_add, norm_neg, hvnorm] at htri
      rw [add_comm] at htri
      linarith [hp_norm r]
    let T_out : Set ℝ := {t | 0 ≤ t ∧ t ≤ 1 ∧ γ t ∉ W r}
    have hT_ne : T_out.Nonempty := ⟨1, zero_le_one, le_rfl, hγ1⟩
    have hT_bdd : BddBelow T_out := ⟨0, fun t ht ↦ ht.1⟩
    let t₁ : ℝ := sInf T_out
    have ht₁_ge0 : 0 ≤ t₁ := le_csInf hT_ne fun t ht ↦ ht.1
    have ht₁_le1 : t₁ ≤ 1 := csInf_le hT_bdd ⟨zero_le_one, le_rfl, hγ1⟩
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγt₁_not : γ t₁ ∉ W r := by
      intro hin
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp ((hW_open r).preimage hγ_cont) t₁ hin
      obtain ⟨t, htT, htt⟩ := Real.lt_sInf_add_pos hT_ne (by linarith : 0 < δ / 2)
      have hdist : dist t t₁ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hle : t₁ ≤ t := csInf_le hT_bdd htT
        constructor <;> linarith
      exact htT.2.2 (hδ_sub hdist)
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_ge0 fun h0 ↦ hγt₁_not (h0 ▸ hγ0)
    have hγt₁_fr : γ t₁ ∈ frontier (W r) := by
      refine ⟨?_, fun hint ↦ hγt₁_not (interior_subset hint)⟩
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n ↦ γ (t₁ * (1 - 1 / ((n : ℝ) + 2))), fun n ↦ ?_, ?_⟩
      · by_contra hnot
        have hlt1 : t₁ * (1 - 1 / ((n : ℝ) + 2)) < t₁ := by
          have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith
        have hge0 : 0 ≤ t₁ * (1 - 1 / ((n : ℝ) + 2)) := by
          have : 1 / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_nonneg ht₁_ge0 (by linarith)
        have hle1 : t₁ * (1 - 1 / ((n : ℝ) + 2)) ≤ 1 := hlt1.le.trans ht₁_le1
        have hle_inf : t₁ ≤ t₁ * (1 - 1 / ((n : ℝ) + 2)) := csInf_le hT_bdd ⟨hge0, hle1, hnot⟩
        linarith
      · have ht_tend : Tendsto (fun n : ℕ ↦ t₁ * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 t₁) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
              fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          simpa using
            (tendsto_const_nhds (x := t₁)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        exact (hγ_cont.tendsto t₁).comp ht_tend
    have hIVT : ContinuousOn (fun t ↦ MvPolynomial.eval (γ t) fε) (Icc 0 t₁) :=
      ((contDiff_mvPolynomial_eval fε).continuous.comp hγ_cont).continuousOn
    have h0_lt : MvPolynomial.eval (γ 0) fε < c := by
      have : γ 0 = p r := by simp [γ]
      rw [this]; exact (hfε_at_p r).trans hc1
    have h1_gt : c < MvPolynomial.eval (γ t₁) fε := hc2.trans_le (hfε_on_fr r _ hγt₁_fr)
    obtain ⟨t, ⟨ht0, htt1⟩, htc⟩ := intermediate_value_Icc ht₁_ge0 hIVT ⟨h0_lt.le, h1_gt.le⟩
    have htt1_lt : t < t₁ := lt_of_le_of_ne htt1 fun heq ↦ by linarith [heq ▸ htc]
    have hγt_W : γ t ∈ W r := by
      by_contra hnot
      have hle := csInf_le hT_bdd ⟨ht0, htt1.trans ht₁_le1, hnot⟩
      linarith
    exact ⟨γ t, hγt_W, htc⟩
  by_cases hs1 : s = 1
  · subst hs1
    let F1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ MvPolynomial.eval x fε
    have hF1_diff : Differentiable ℝ F1 :=
      differentiable_pi.mpr fun _ ↦ (contDiff_mvPolynomial_eval fε).differentiable (by simp)
    have hcrit_null : volume (F1 '' {x | ¬Function.Surjective (fderiv ℝ F1 x)}) = 0 :=
      hF1_diff.addHaar_image_criticalPoints_eq_zero volume rfl
    let box : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Ioo c_lo c_hi
    have hbox_pos : volume box ≠ 0 := by
      rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_one, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hclo_lt_chi)).ne'
    have hne : (box \ F1 '' {x | ¬Function.Surjective (fderiv ℝ F1 x)}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact hbox_pos (measure_mono_null hemp hcrit_null)
    obtain ⟨y, hy_box, hy_reg⟩ := hne
    let c : ℝ := y 0
    have hc1 : c_lo < c := (hy_box 0 (mem_univ _)).1
    have hc2 : c < c_hi := (hy_box 0 (mem_univ _)).2
    choose x hxW hxc using hlevel_nonempty c hc1 hc2
    have hx_inj : Function.Injective x := by
      intro r₁ r₂ heq
      by_contra hne'
      exact Set.disjoint_left.mp (hW_disj r₁ r₂ hne') (hxW r₁) (heq ▸ hxW r₂)
    let P1 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ fε - MvPolynomial.C c
    have hcard : K = (Finset.univ.image x).card := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    have hbound := card_realRegularZeros_le_prod_deg P1 (fun _ ↦ 2 * d) (fun _ ↦ by omega)
      (fun _ ↦ by
        dsimp only [P1]
        rw [sub_eq_add_neg, ← map_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le hfε_deg ?_)
        rw [MvPolynomial.totalDegree_C]
        omega)
      (Finset.univ.image x) (by
        intro z hz
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
        refine ⟨fun _ ↦ by simp [P1, hxc r], ?_⟩
        have hsurj : Function.Surjective (fderiv ℝ F1 (x r)) := by
          by_contra hns
          apply hy_reg
          refine ⟨x r, hns, funext fun j ↦ ?_⟩
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj; exact hxc r
        have hP1_eq : (fun z : Fin 1 → ℝ ↦ fun i : Fin 1 ↦ MvPolynomial.eval z (P1 i)) =
            fun z ↦ F1 z - (fun _ ↦ c) := by
          funext z i; simp [P1, F1]
        rw [hP1_eq]
        have hfder_eq : fderiv ℝ (fun z ↦ F1 z - (fun _ ↦ c)) (x r) = fderiv ℝ F1 (x r) :=
          ((hF1_diff (x r)).hasFDerivAt.sub_const _).fderiv
        rw [hfder_eq]
        have hinj : Function.Injective (fderiv ℝ F1 (x r)) :=
          LinearMap.injective_iff_surjective.mpr hsurj
        let eF1 : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) :=
          LinearEquiv.ofBijective (fderiv ℝ F1 (x r)).toLinearMap ⟨hinj, hsurj⟩
        have hmul : (eF1 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)).det *
            (eF1.symm : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)).det = 1 := by
          rw [← LinearMap.det_comp]
          have hcomp : (eF1 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)).comp
              (eF1.symm : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) = LinearMap.id :=
            LinearMap.ext fun v ↦ eF1.apply_symm_apply v
          rw [hcomp, LinearMap.det_id]
        exact left_ne_zero_of_mul_eq_one hmul)
    simpa using hbound
  -- Case `s ≥ 2`: Morse–Sard on `fε : ℝ^s → ℝ` and equal-dim Sard on `Θ : U → ℝ × ℝ^{s-1}`!
  have hs2 : 2 ≤ s := by omega
  let Gfn : (Fin s → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x fε
  let CritG : Set ℝ := Gfn '' {x | ¬Function.Surjective (fderiv ℝ Gfn x)}
  have hG_crit_null : volume CritG = 0 :=
    (contDiff_mvPolynomial_eval fε).addHaar_image_criticalPoints_eq_zero volume (by simp)
  let U : Set (Fin s → ℝ) := {x | MvPolynomial.eval x (MvPolynomial.pderiv ⟨0, by omega⟩ fε) ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne_fun (contDiff_mvPolynomial_eval _).continuous continuous_const
  let Θ : (Fin s → ℝ) → ℝ × (Fin (s - 1) → ℝ) := fun x ↦
    (MvPolynomial.eval x fε, fun j ↦
      MvPolynomial.eval x (MvPolynomial.pderiv ⟨j.val + 1, by omega⟩ fε) /
        MvPolynomial.eval x (MvPolynomial.pderiv ⟨0, by omega⟩ fε))
  have hΘ_diff : ∀ x ∈ U, DifferentiableAt ℝ Θ x := by
    intro x hx
    refine ((contDiff_mvPolynomial_eval fε).differentiable (by simp) x).prodMk
      (differentiableAt_pi.mpr fun j ↦ ?_)
    have hnum : DifferentiableAt ℝ
        (fun y ↦ MvPolynomial.eval y (MvPolynomial.pderiv ⟨j.val + 1, by omega⟩ fε)) x :=
      (contDiff_mvPolynomial_eval _).differentiable (by simp) x
    have hden : DifferentiableAt ℝ
        (fun y ↦ MvPolynomial.eval y (MvPolynomial.pderiv ⟨0, by omega⟩ fε)) x :=
      (contDiff_mvPolynomial_eval _).differentiable (by simp) x
    have hinv : DifferentiableAt ℝ
        (fun y ↦ (MvPolynomial.eval y (MvPolynomial.pderiv ⟨0, by omega⟩ fε))⁻¹) x :=
      (differentiableAt_inv (𝕜 := ℝ) hx).comp x hden
    have hmul : DifferentiableAt ℝ
        (fun y ↦ MvPolynomial.eval y (MvPolynomial.pderiv ⟨j.val + 1, by omega⟩ fε) •
          (MvPolynomial.eval y (MvPolynomial.pderiv ⟨0, by omega⟩ fε))⁻¹) x :=
      hnum.smul hinv
    simpa only [div_eq_mul_inv, smul_eq_mul] using hmul
  have hdimΘ : Module.finrank ℝ (Fin s → ℝ) = Module.finrank ℝ (ℝ × (Fin (s - 1) → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let CritΘ : Set (ℝ × (Fin (s - 1) → ℝ)) :=
    Θ '' {x ∈ U | ¬Function.Surjective (fderiv ℝ Θ x)}
  have hΘ_null : volume CritΘ = 0 := by
    rw [Measure.volume_eq_prod]
    exact TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin
      (volume.prod volume) hdimΘ
      (fun x hx ↦ (hΘ_diff x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx ↦ hx.2)
  -- Pick `(c, a) ∈ (c_lo, c_hi) × (0, 1)^{s-1}` avoiding both `CritG ×ˢ univ` and `CritΘ`!
  let cube : Set (Fin (s - 1) → ℝ) := Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1
  have hcube_vol : volume cube = 1 := by
    rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, one_pow]
  let box : Set (ℝ × (Fin (s - 1) → ℝ)) := Ioo c_lo c_hi ×ˢ cube
  have hbox_pos : volume box ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hcube_vol, mul_one, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hclo_lt_chi)).ne'
  have hbad1 : volume (CritG ×ˢ cube) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hG_crit_null, zero_mul]
  have hbad_null : volume ((CritG ×ˢ cube) ∪ CritΘ) = 0 :=
    measure_union_null hbad1 hΘ_null
  have hne_ca : (box \ ((CritG ×ˢ cube) ∪ CritΘ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hbox_pos (measure_mono_null hemp hbad_null)
  obtain ⟨⟨c, a⟩, ⟨⟨hc1, hc2⟩, ha_cube⟩, hreg_ca⟩ := hne_ca
  have hc_reg : c ∉ CritG := fun h ↦ hreg_ca (Or.inl ⟨h, ha_cube⟩)
  have hca_reg : (c, a) ∉ CritΘ := fun h ↦ hreg_ca (Or.inr h)
  -- For each `r : Fin K`, minimize `L_a(x) = x 0 + ∑ j, a j * x (j + 1)` on `cl(W r) ∩ {fε = c}`!
  let L : (Fin s → ℝ) → ℝ := fun y ↦
    y ⟨0, by omega⟩ + ∑ j : Fin (s - 1), a j * y ⟨j.val + 1, by omega⟩
  have hL_cont : Continuous L := by
    refine (continuous_apply _).add ?_
    induction (Finset.univ : Finset (Fin (s - 1))) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (continuous_const.mul (continuous_apply _)).add ih
  have hex_min : ∀ r : Fin K, ∃ x ∈ W r, MvPolynomial.eval x fε = c ∧
      (∀ y ∈ W r, MvPolynomial.eval y fε = c → L x ≤ L y) := by
    intro r
    let Lr : Set (Fin s → ℝ) := closure (W r) ∩ {y | MvPolynomial.eval y fε = c}
    have hLr_comp : IsCompact Lr := by
      refine (isCompact_closedBall (0 : Fin s → ℝ) R₀).of_isClosed_subset
        (isClosed_closure.inter (isClosed_singleton.preimage
          (contDiff_mvPolynomial_eval fε).continuous)) ?_
      intro y hy
      have hsub : closure (W r) ⊆ Metric.closedBall 0 R₀ :=
        closure_minimal (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall
      exact hsub hy.1
    obtain ⟨x₀, hx₀W, hx₀c⟩ := hlevel_nonempty c hc1 hc2 r
    have hLr_ne : Lr.Nonempty := ⟨x₀, subset_closure hx₀W, hx₀c⟩
    obtain ⟨xr, hxr_mem, hxr_min⟩ := hLr_comp.exists_isMinOn hLr_ne hL_cont.continuousOn
    have hxr_W : xr ∈ W r := by
      by_contra hnot
      have hfr : xr ∈ frontier (W r) := ⟨hxr_mem.1, fun hint ↦ hnot (interior_subset hint)⟩
      have hge := hfε_on_fr r xr hfr
      have heq : MvPolynomial.eval xr fε = c := hxr_mem.2
      linarith
    exact ⟨xr, hxr_W, hxr_mem.2, fun y hyW hyc ↦ hxr_min ⟨subset_closure hyW, hyc⟩⟩
  choose x hxW hxc hxmin using hex_min
  have hx_inj : Function.Injective x := by
    intro r₁ r₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hW_disj r₁ r₂ hne) (hxW r₁) (heq ▸ hxW r₂)
  -- At each `x r`, Lagrange multipliers give `x r ∈ U` and `Θ (x r) = (c, a)`!
  have hx_lag : ∀ r : Fin K,
      MvPolynomial.eval (x r) (MvPolynomial.pderiv ⟨0, by omega⟩ fε) ≠ 0 ∧
      ∀ j : Fin (s - 1),
        MvPolynomial.eval (x r) (MvPolynomial.pderiv ⟨j.val + 1, by omega⟩ fε) =
          a j * MvPolynomial.eval (x r) (MvPolynomial.pderiv ⟨0, by omega⟩ fε) := by
    intro r
    have hgrad : ∃ k : Fin s, MvPolynomial.eval (x r) (MvPolynomial.pderiv k fε) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hc_reg
      refine ⟨x r, ?_, hxc r⟩
      have hfd : fderiv ℝ Gfn (x r) = 0 := by
        rw [(hasFDerivAt_mvPolynomial_eval fε (x r)).fderiv]
        simp [hall]
      intro hsurj
      obtain ⟨v, hv⟩ := hsurj 1
      simp [hfd] at hv
    exact lagrange_min_on_levelSet hs2 fε c a (hW_open r) (hxW r) (hxc r) (hxmin r) hgrad
  -- Define polynomial system `P : Fin s → MvPolynomial (Fin s) ℝ` with degrees `(2d, 2d-1, ...,
  -- 2d-1)`.
  let P : Fin s → MvPolynomial (Fin s) ℝ := fun i ↦
    if hi : i.val = 0 then fε - MvPolynomial.C c
    else MvPolynomial.pderiv i fε -
      MvPolynomial.C (a ⟨i.val - 1, by omega⟩) * MvPolynomial.pderiv ⟨0, by omega⟩ fε
  let dvec : Fin s → ℕ := fun i ↦ if i.val = 0 then 2 * d else 2 * d - 1
  have hdvec_pos : ∀ i : Fin s, 1 ≤ dvec i := fun i ↦ by
    dsimp only [dvec]; split_ifs <;> omega
  have hP_deg : ∀ i : Fin s, (P i).totalDegree ≤ dvec i := by
    intro i
    dsimp only [P, dvec]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      rw [sub_eq_add_neg, ← map_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le hfε_deg ?_)
      rw [MvPolynomial.totalDegree_C]
      omega
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pderiv_le i fε).trans (Nat.sub_le_sub_right hfε_deg 1)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pderiv_le _ fε).trans (Nat.sub_le_sub_right hfε_deg 1)
  have hprod_dvec : ∏ i : Fin s, dvec i = 2 * d * (2 * d - 1) ^ (s - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin s))]
    have h0 : dvec ⟨0, by omega⟩ = 2 * d := by simp [dvec]
    rw [h0]
    congr 1
    have hconst : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin s), dvec i = 2 * d - 1 := by
      intro i hi
      have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [dvec, hne]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  -- Coordinate splitting equivalence `eSplit : (Fin s → ℝ) ≃L[ℝ] ℝ × (Fin (s - 1) → ℝ)`:
  let eSplit : (Fin s → ℝ) ≃L[ℝ] (ℝ × (Fin (s - 1) → ℝ)) :=
    { toFun := fun v ↦ (v ⟨0, by omega⟩, fun j ↦ v ⟨j.val + 1, by omega⟩)
      invFun := fun p i ↦ if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      left_inv := fun v ↦ by
        funext i; by_cases hi : i.val = 0
        · simp [hi, show (⟨0, by omega⟩ : Fin s) = i from Fin.ext hi.symm]
        · simp [hi, show (⟨i.val - 1 + 1, by omega⟩ : Fin s) = i from Fin.ext (by dsimp; omega)]
      right_inv := fun ⟨t, w⟩ ↦ by
        refine Prod.ext (by simp) (funext fun j ↦ ?_)
        simp
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      continuous_toFun := (continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
      continuous_invFun := continuous_pi fun i ↦ by
        by_cases hi : i.val = 0
        · simpa [hi] using continuous_fst
        · simp only [hi, ↓reduceDIte]
          exact (continuous_apply _).comp continuous_snd }
  have hcardK_eq : K = (Finset.univ.image x).card := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  rw [hcardK_eq, ← hprod_dvec]
  refine card_realRegularZeros_le_prod_deg P dvec hdvec_pos hP_deg (Finset.univ.image x) ?_
  intro z hz
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hd0, hdj⟩ := hx_lag r
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp only [P]
    by_cases hi : i.val = 0
    · simp [hi, hxc r]
    · simp only [hi, ↓reduceDIte, map_sub, map_mul, MvPolynomial.eval_C]
      have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin (s - 1)).val + 1, by omega⟩ : Fin s) = i :=
        Fin.ext (by dsimp; omega)
      have h := hdj ⟨i.val - 1, by omega⟩
      rw [hidx] at h
      linarith
  -- Show Jacobian `fderiv ℝ FP (x r)` is bijective via `eSplit ∘ FP = φ` and `Dφ = diagL ∘ DΘ`!
  let FP : (Fin s → ℝ) → (Fin s → ℝ) := fun y i ↦ MvPolynomial.eval y (P i)
  let φ : (Fin s → ℝ) → ℝ × (Fin (s - 1) → ℝ) := fun y ↦ eSplit (FP y)
  have hΘ_xr : Θ (x r) = (c, a) := by
    refine Prod.ext (hxc r) (funext fun j ↦ ?_)
    dsimp only [Θ]
    rw [hdj j, mul_div_cancel_right₀ _ hd0]
  have hΘ_surj : Function.Surjective (fderiv ℝ Θ (x r)) := by
    by_contra hns
    exact hca_reg ⟨x r, ⟨hd0, hns⟩, hΘ_xr⟩
  let d0val : ℝ := MvPolynomial.eval (x r) (MvPolynomial.pderiv ⟨0, by omega⟩ fε)
  let diagL : (ℝ × (Fin (s - 1) → ℝ)) →L[ℝ] (ℝ × (Fin (s - 1) → ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin (s - 1) → ℝ)).prod
      (d0val • ContinuousLinearMap.snd ℝ ℝ (Fin (s - 1) → ℝ))
  have hdiag_bij : Function.Bijective diagL := by
    constructor
    · intro p₁ p₂ hp
      have h1 : p₁.1 = p₂.1 := by simpa [diagL] using congrArg Prod.fst hp
      have h2 : d0val • p₁.2 = d0val • p₂.2 := by simpa [diagL] using congrArg Prod.snd hp
      exact Prod.ext h1 (smul_right_injective (Fin (s - 1) → ℝ) hd0 h2)
    · intro q
      refine ⟨(q.1, d0val⁻¹ • q.2), Prod.ext rfl ?_⟩
      simp only [diagL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
        smul_apply, smul_smul]
      rw [mul_inv_cancel₀ (show d0val ≠ 0 from hd0), one_smul]
  -- Prove `HasFDerivAt φ (diagL.comp (fderiv ℝ Θ (x r))) (x r)` via product rule on `U`!
  have hφ_der : HasFDerivAt φ (diagL.comp (fderiv ℝ Θ (x r))) (x r) := by
    let ψ : (Fin s → ℝ) → ℝ × (Fin (s - 1) → ℝ) := fun y ↦
      ((Θ y).1 - c,
        fun j ↦ MvPolynomial.eval y (MvPolynomial.pderiv ⟨0, by omega⟩ fε) * ((Θ y).2 j - a j))
    have hev : φ =ᶠ[𝓝 (x r)] ψ := by
      filter_upwards [hU_open.mem_nhds hd0] with y hy
      refine Prod.ext (by simp [φ, ψ, eSplit, FP, P, Θ]) (funext fun j ↦ ?_)
      simp only [φ, ψ, eSplit, FP, P, Θ, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, show j.val + 1 ≠ 0 by omega, ↓reduceDIte,
        Nat.add_sub_cancel, map_sub, map_mul, MvPolynomial.eval_C]
      have hy0 : MvPolynomial.eval y (MvPolynomial.pderiv ⟨0, by omega⟩ fε) ≠ 0 := hy
      field_simp [hy0]
    have hΘ_has : HasFDerivAt Θ (fderiv ℝ Θ (x r)) (x r) := (hΘ_diff (x r) hd0).hasFDerivAt
    have hψ_der : HasFDerivAt ψ (diagL.comp (fderiv ℝ Θ (x r))) (x r) := by
      have h1 : HasFDerivAt (fun y ↦ (Θ y).1 - c)
          ((ContinuousLinearMap.fst ℝ ℝ (Fin (s - 1) → ℝ)).comp (fderiv ℝ Θ (x r))) (x r) :=
        (hasFDerivAt_fst.comp (x r) hΘ_has).sub_const c
      have h2 : HasFDerivAt
          (fun y j ↦ MvPolynomial.eval y (MvPolynomial.pderiv ⟨0, by omega⟩ fε) * ((Θ y).2 j - a j))
          ((d0val • ContinuousLinearMap.snd ℝ ℝ (Fin (s - 1) → ℝ)).comp (fderiv ℝ Θ (x r)))
          (x r) := by
        have hL2 : (d0val • ContinuousLinearMap.snd ℝ ℝ (Fin (s - 1) → ℝ)).comp
            (fderiv ℝ Θ (x r)) =
            ContinuousLinearMap.pi fun j ↦
              d0val • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s - 1) ↦ ℝ) j).comp
                (ContinuousLinearMap.snd ℝ ℝ (Fin (s - 1) → ℝ))).comp (fderiv ℝ Θ (x r))) := by
          refine ContinuousLinearMap.ext fun v ↦ funext fun j ↦ ?_
          simp
        rw [hL2, hasFDerivAt_pi]
        intro j
        have hd0_at := ((contDiff_mvPolynomial_eval
          (MvPolynomial.pderiv ⟨0, by omega⟩ fε)).differentiable (by simp) (x r)).hasFDerivAt
        have hΘj_at : HasFDerivAt (fun y ↦ (Θ y).2 j - a j)
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s - 1) ↦ ℝ) j).comp
              (ContinuousLinearMap.snd ℝ ℝ (Fin (s - 1) → ℝ))).comp (fderiv ℝ Θ (x r))) (x r) :=
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s - 1) ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin (s - 1) →
              ℝ))).hasFDerivAt.comp (x r) hΘ_has).sub_const
            (a j)
        have hmul := hd0_at.mul hΘj_at
        have hzero : (Θ (x r)).2 j - a j = 0 := by rw [hΘ_xr]; simp
        convert hmul using 1
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [hzero, d0val]
      exact h1.prodMk h2
    exact hψ_der.congr_of_eventuallyEq hev
  have hFP_eq : FP = fun y ↦ eSplit.symm (φ y) := funext fun y ↦ (eSplit.symm_apply_apply _).symm
  have hFP_der : HasFDerivAt FP
      ((eSplit.symm : (ℝ × (Fin (s - 1) → ℝ)) →L[ℝ] (Fin s → ℝ)).comp
        (diagL.comp (fderiv ℝ Θ (x r)))) (x r) := by
    rw [hFP_eq]
    exact eSplit.symm.hasFDerivAt.comp (x r) hφ_der
  rw [hFP_der.fderiv]
  have hΘ_bij : Function.Bijective (fderiv ℝ Θ (x r)) := by
    let eDim : (Fin s → ℝ) ≃ₗ[ℝ] (ℝ × (Fin (s - 1) → ℝ)) := eSplit.toLinearEquiv
    have hcomp_surj :
        Function.Surjective (eDim.symm.toLinearMap.comp (fderiv ℝ Θ (x r)).toLinearMap) :=
      eDim.symm.surjective.comp hΘ_surj
    have hcomp_inj :
        Function.Injective (eDim.symm.toLinearMap.comp (fderiv ℝ Θ (x r)).toLinearMap) :=
      LinearMap.injective_iff_surjective.mpr hcomp_surj
    exact ⟨fun u v huv ↦ hcomp_inj (by simp [huv]), hΘ_surj⟩
  have hbij : Function.Bijective
      (((eSplit.symm : (ℝ × (Fin (s - 1) → ℝ)) →L[ℝ] (Fin s → ℝ)).comp
        (diagL.comp (fderiv ℝ Θ (x r)))).toLinearMap) :=
    eSplit.symm.bijective.comp (hdiag_bij.comp hΘ_bij)
  let eFP : (Fin s → ℝ) ≃ₗ[ℝ] (Fin s → ℝ) := LinearEquiv.ofBijective _ hbij
  have hmul : (eFP : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ)).det *
      (eFP.symm : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ)).det = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (eFP : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ)).comp
        (eFP.symm : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ)) = LinearMap.id :=
      LinearMap.ext fun v ↦ eFP.apply_symm_apply v
    rw [hcomp, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one hmul

end Papers.arxiv_2401_05841
