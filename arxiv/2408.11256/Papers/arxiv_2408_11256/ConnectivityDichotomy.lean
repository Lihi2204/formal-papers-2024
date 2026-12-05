module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.EquipotentialsConnectedness

import PaperLib.Topology.Covering.Section
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Sets.Compacts
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Covering.Proper

/-!
# Annulus Covering Lifts and Preimage Components of Jordan Curves

Formalization of the topological covering and preimage-component machinery for Lemmas 4.5–4.6
(`\label{lem:mandel}`, `\label{lem:notmandel}`) and Theorem 1.2 (`\label{thm:conn}`) of Broderius
and Fletcher, *An analogue of Green's functions for quasiregular maps* (`arXiv:2408.11256`),
under standard Lean axioms.

## Main declarations

- `isJordanCurve_component_preimage_jordanCurve`: every connected component of
  `(H_{K,\theta,c}^m)^{-1}(C)` for a Jordan curve `C` disjoint from the critical values
  `{(H_{K,\theta,c})^{j+1}(0) : j < m}` is itself a Jordan curve `K_comp` mapping onto `C` with
  `H_{K,\theta,c}^m(\mathrm{jordanInside}\ K_{\mathrm{comp}}) = \mathrm{jordanInside}\ C`.
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric OnePoint TauCeti

/-! ### 1. Finite-Point Local Power Structure and Proper Restrictions -/

/-- Away from the finite critical-value set $\{(H_{K,\theta,c})^{j+1}(0) : j < m\}$, the $m$-th
iterate $H_{K,\theta,c}^m$ is a local homeomorphism on $\mathbb{C}$. -/
private lemma isLocalHomeomorphOn_iterate_qrQuad_compl_critVals {K : ℝ} (hK : 1 < K) (θ : ℝ)
    (c : ℂ) (m : ℕ) :
    IsLocalHomeomorphOn ((qrQuad K θ c)^[m])
      ({z : ℂ | ∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ (qrQuad K θ c)^[m] z}) := by
  induction m with
  | zero =>
    intro z _
    exact ⟨OpenPartialHomeomorph.refl ℂ, trivial, rfl⟩
  | succ m ih =>
    intro z hz
    have hstep : (qrQuad K θ c)^[m + 1] = qrQuad K θ c ∘ (qrQuad K θ c)^[m] :=
      Function.iterate_succ' (qrQuad K θ c) m
    have hz_m : (qrQuad K θ c)^[m] z ≠ 0 := by
      intro h0
      have hcrit := hz 0 (Nat.zero_lt_succ m)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h0] at hcrit
      exact hcrit rfl
    have hz_prev : ∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ (qrQuad K θ c)^[m] z := by
      intro j hj heq
      have hcrit := hz (j + 1) (Nat.succ_lt_succ hj)
      rw [Function.iterate_succ_apply' (qrQuad K θ c) (j + 1), heq,
        ← Function.iterate_succ_apply' (qrQuad K θ c) m] at hcrit
      exact hcrit rfl
    have hsq_loc : IsLocalHomeomorphOn (fun u : ℂ ↦ u ^ 2 + c) ({(0 : ℂ)} : Set ℂ)ᶜ := by
      intro u hu
      have hu0 : u ≠ 0 := hu
      let U : Set ℂ := {w : ℂ | 0 < (w / u).re}
      have hU_open : IsOpen U :=
        isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const u))
      have hu_U : u ∈ U := by simp [U, hu0]
      have hU_inj : InjOn (fun w : ℂ ↦ w ^ 2 + c) U := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hsq : w₁ ^ 2 = w₂ ^ 2 := by linear_combination heq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · exact h1
        · exfalso
          have h1 : 0 < (w₁ / u).re := hw₁
          have h2' : 0 < (w₂ / u).re := hw₂
          rw [h2, neg_div, Complex.neg_re] at h1
          linarith
      have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ 2 + c) U :=
        ((differentiable_pow 2).add_const c).differentiableOn
      exact ⟨hdiff.toOpenPartialHomeomorph hU_open hU_inj,
        ⟨(hdiff.toOpenPartialHomeomorph_source hU_open hU_inj).symm ▸ hu_U,
          (hdiff.toOpenPartialHomeomorph_coe hU_open hU_inj).symm⟩⟩
    have hstretch_ne : stretchHomeomorph (zero_lt_one.trans hK) θ ((qrQuad K θ c)^[m] z) ≠ 0 := by
      intro h0
      apply hz_m
      apply (stretchHomeomorph (zero_lt_one.trans hK) θ).injective
      rw [h0, stretchHomeomorph_apply, stretchMap_apply]
      simp
    obtain ⟨e₂, he₂_src, he₂_eq⟩ := hsq_loc _ hstretch_ne
    obtain ⟨e₁, he₁_src, he₁_eq⟩ := ih z hz_prev
    let e_outer : OpenPartialHomeomorph ℂ ℂ :=
      (stretchHomeomorph (zero_lt_one.trans hK) θ).transOpenPartialHomeomorph e₂
    refine ⟨e₁.trans e_outer, ⟨he₁_src, ?_⟩, ?_⟩
    · simp only [e_outer, Homeomorph.transOpenPartialHomeomorph_source,
        OpenPartialHomeomorph.symm_symm, mem_preimage]
      have he₁z : e₁ z = (qrQuad K θ c)^[m] z := (congrFun he₁_eq z).symm
      rwa [he₁z]
    · ext w
      simp only [OpenPartialHomeomorph.trans_apply, e_outer,
        Homeomorph.transOpenPartialHomeomorph_apply, hstep, Function.comp_apply, qrQuad_apply,
        quadPoly_apply]
      rw [← congrFun he₁_eq w]
      exact congrFun he₂_eq (stretchMap K θ ((qrQuad K θ c)^[m] w))

/-- Properness of `(qrQuad K θ c)^[m] : ℂ → ℂ` on the complex plane. -/
private lemma isProperMap_iterate_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ) :
    IsProperMap ((qrQuad K θ c)^[m]) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(continuous_qrQuad K θ c).iterate m, fun K₀ hK₀ ↦ ?_⟩
  have hcomp_sph : IsCompact (onePointQrQuadIterate K θ c m ⁻¹' (OnePoint.some '' K₀)) :=
    (isProperMap_onePointQrQuadIterate hK θ c m).isCompact_preimage
      (hK₀.image OnePoint.continuous_coe)
  have hpre_eq : OnePoint.some '' (((qrQuad K θ c)^[m]) ⁻¹' K₀) =
      onePointQrQuadIterate K θ c m ⁻¹' (OnePoint.some '' K₀) := by
    ext x; induction x using OnePoint.rec <;> simp
  rw [← hpre_eq] at hcomp_sph
  exact (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff).mpr hcomp_sph

/-- Universal covering map $\pi_d : \mathbb{R} \times \mathrm{Ioo}(r_-, r_+) \to A(r_-, r_+)$ given
by $\pi_d(x, r) = r \exp(2\pi i x / d)$. -/
private noncomputable def annulusScaledCover (r_minus r_plus : ℝ) (d : ℕ)
    (q : ℝ × Set.Ioo r_minus r_plus) : ℂ :=
  ((q.2.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((q.1 / (d : ℝ) : ℝ) : ℂ))

private lemma norm_annulusScaledCover {r_minus r_plus : ℝ} (hr_nn : 0 ≤ r_minus) (d : ℕ)
    (q : ℝ × Set.Ioo r_minus r_plus) :
    ‖annulusScaledCover r_minus r_plus d q‖ = q.2.1 := by
  have hpos : 0 < q.2.1 := hr_nn.trans_lt q.2.2.1
  rw [annulusScaledCover, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    show 2 * Real.pi * Complex.I * ((q.1 / (d : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * (q.1 / (d : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma mem_annulus_annulusScaledCover {r_minus r_plus : ℝ} (hr_nn : 0 ≤ r_minus) (d : ℕ)
    (q : ℝ × Set.Ioo r_minus r_plus) :
    annulusScaledCover r_minus r_plus d q ∈
      {w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus} :=
  ⟨by rw [norm_annulusScaledCover hr_nn]; exact q.2.2.1,
    by rw [norm_annulusScaledCover hr_nn]; exact q.2.2.2⟩

private lemma continuous_annulusScaledCover (r_minus r_plus : ℝ) (d : ℕ) :
    Continuous (annulusScaledCover r_minus r_plus d) := by
  unfold annulusScaledCover
  fun_prop

private lemma surjective_annulusScaledCover {r_minus r_plus : ℝ} (hr_nn : 0 ≤ r_minus)
    {d : ℕ} (hd : 1 ≤ d) :
    Function.Surjective (fun q : ℝ × Set.Ioo r_minus r_plus ↦
      (⟨annulusScaledCover r_minus r_plus d q,
        mem_annulus_annulusScaledCover hr_nn d q⟩ :
        ↥{w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus})) := by
  rintro ⟨w, hw_lo, hw_hi⟩
  have hw_pos : 0 < ‖w‖ := hr_nn.trans_lt hw_lo
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let x : ℝ := (d : ℝ) * Complex.arg w / (2 * Real.pi)
  refine ⟨(x, ⟨‖w‖, hw_lo, hw_hi⟩), Subtype.ext ?_⟩
  dsimp [annulusScaledCover, x]
  have harg : (2 * Real.pi * Complex.I *
      ((((d : ℝ) * Complex.arg w / (2 * Real.pi)) / (d : ℝ) : ℝ) : ℂ)) =
      (Complex.arg w : ℂ) * Complex.I := by
    push_cast
    field_simp [Real.pi_ne_zero, hd_pos.ne']
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd_pos.ne')
  rw [harg, Complex.norm_mul_exp_arg_mul_I]

private lemma isLocalHomeomorph_annulusScaledCover {r_minus r_plus : ℝ} (hr_nn : 0 ≤ r_minus)
    {d : ℕ} (hd : 1 ≤ d) :
    IsLocalHomeomorph (fun q : ℝ × Set.Ioo r_minus r_plus ↦
      (⟨annulusScaledCover r_minus r_plus d q,
        mem_annulus_annulusScaledCover hr_nn d q⟩ :
        ↥{w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus})) := by
  let A_ann : Set ℂ := {w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus}
  have hA_open : IsOpen A_ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  intro q₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let θ₀ : ℝ := 2 * Real.pi * (q₀.1 / (d : ℝ))
  let rot₀ : ℂ := Complex.exp (-((θ₀ : ℝ) : ℂ) * Complex.I)
  have hrot₀_norm : ‖rot₀‖ = 1 := by
    dsimp [rot₀]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  let U_dom : Set (ℝ × Set.Ioo r_minus r_plus) :=
    {q : ℝ × Set.Ioo r_minus r_plus | |q.1 - q₀.1| < (d : ℝ) / 4}
  have hU_open : IsOpen U_dom :=
    isOpen_lt (continuous_abs.comp ((continuous_fst).sub continuous_const)) continuous_const
  have hq₀_U : q₀ ∈ U_dom := by
    simp [U_dom, div_pos hd_pos (by norm_num : (0 : ℝ) < 4)]
  let V_cod : Set ↥A_ann := {w : ↥A_ann | 0 < (w.1 * rot₀).re}
  have hV_open : IsOpen V_cod :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_subtype_val).mul continuous_const))
  let toF : ℝ × Set.Ioo r_minus r_plus → ↥A_ann := fun q ↦
    ⟨annulusScaledCover r_minus r_plus d q, mem_annulus_annulusScaledCover hr_nn d q⟩
  let invF : ↥A_ann → ℝ × Set.Ioo r_minus r_plus := fun w ↦
    (q₀.1 + (d : ℝ) * (w.1 * rot₀).arg / (2 * Real.pi),
      ⟨‖w.1‖, w.2.1, w.2.2⟩)
  have hmaps_to : MapsTo toF U_dom V_cod := by
    intro q hq
    dsimp [V_cod, toF, annulusScaledCover, rot₀, θ₀]
    have hpos : 0 < q.2.1 := hr_nn.trans_lt q.2.2.1
    set α : ℝ := 2 * Real.pi * ((q.1 - q₀.1) / (d : ℝ))
    have hprod : ((q.2.1 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((q.1 / (d : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-((2 * Real.pi * (q₀.1 / (d : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((q.2.1 : ℝ) : ℂ) * Complex.exp ((α : ℝ) * Complex.I) := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; dsimp [α]; push_cast; ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
    refine mul_pos hpos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · have h1 : -((d : ℝ) / 4) < q.1 - q₀.1 := (abs_lt.mp hq).1
      have h2 : -(Real.pi / 2) = 2 * Real.pi * (-((d : ℝ) / 4) / (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      rw [h2]; dsimp [α]; gcongr
    · have h1 : q.1 - q₀.1 < (d : ℝ) / 4 := (abs_lt.mp hq).2
      have h2 : Real.pi / 2 = 2 * Real.pi * (((d : ℝ) / 4) / (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      rw [h2]; dsimp [α]; gcongr
  have hleft : LeftInvOn invF toF U_dom := by
    intro q hq
    have hpos : 0 < q.2.1 := hr_nn.trans_lt q.2.2.1
    set α : ℝ := 2 * Real.pi * ((q.1 - q₀.1) / (d : ℝ))
    have hprod : (toF q).1 * rot₀ = ((q.2.1 : ℝ) : ℂ) * Complex.exp ((α : ℝ) * Complex.I) := by
      dsimp [toF, annulusScaledCover, rot₀, θ₀, α]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hα_lo : -Real.pi < α := by
      have h1 : -((d : ℝ) / 4) < q.1 - q₀.1 := (abs_lt.mp hq).1
      have h2 : -Real.pi < 2 * Real.pi * (-((d : ℝ) / 4) / (d : ℝ)) := by
        have heq : 2 * Real.pi * (-((d : ℝ) / 4) / (d : ℝ)) = -(Real.pi / 2) := by
          field_simp [hd_pos.ne']; ring
        rw [heq]; linarith [Real.pi_pos]
      dsimp [α] at *; nlinarith [Real.pi_pos, div_lt_div_of_pos_right h1 hd_pos]
    have hα_hi : α ≤ Real.pi := by
      have h1 : q.1 - q₀.1 < (d : ℝ) / 4 := (abs_lt.mp hq).2
      have h2 : 2 * Real.pi * (((d : ℝ) / 4) / (d : ℝ)) ≤ Real.pi := by
        have heq : 2 * Real.pi * (((d : ℝ) / 4) / (d : ℝ)) = Real.pi / 2 := by
          field_simp [hd_pos.ne']; ring
        rw [heq]; linarith [Real.pi_pos]
      dsimp [α] at *; nlinarith [Real.pi_pos, div_lt_div_of_pos_right h1 hd_pos]
    have harg_eq : ((toF q).1 * rot₀).arg = α := by
      rw [hprod, Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hα_lo, by linarith [Real.pi_pos, Real.two_pi_pos]⟩]
    ext
    · dsimp [invF]; rw [harg_eq]; dsimp [α]; field_simp [Real.pi_ne_zero, hd_pos.ne']; ring
    · simp [invF, toF, norm_annulusScaledCover hr_nn]
  have hright : RightInvOn invF toF V_cod := by
    intro w hw
    have hw_pos : 0 < ‖w.1‖ := hr_nn.trans_lt w.2.1
    have hrot_inv : Complex.exp (((θ₀ : ℝ) : ℂ) * Complex.I) * rot₀ = 1 := by
      dsimp [rot₀]; rw [← Complex.exp_add]; simp
    apply Subtype.ext
    dsimp [toF, invF, annulusScaledCover, θ₀]
    have hexp_split : (2 * Real.pi * Complex.I *
        (((q₀.1 + (d : ℝ) * (w.1 * rot₀).arg / (2 * Real.pi)) / (d : ℝ) : ℝ) : ℂ)) =
        ((θ₀ : ℝ) : ℂ) * Complex.I + ((w.1 * rot₀).arg : ℂ) * Complex.I := by
      dsimp [θ₀]; push_cast
      field_simp [Real.pi_ne_zero, hd_pos.ne']
      rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    rw [hexp_split, Complex.exp_add, ← mul_assoc,
      show ‖w.1‖ = ‖w.1 * rot₀‖ by rw [norm_mul, hrot₀_norm, mul_one],
      mul_assoc (((‖w.1 * rot₀‖ : ℝ) : ℂ)), mul_comm (Complex.exp (((θ₀ : ℝ) : ℂ) * Complex.I)),
      ← mul_assoc (((‖w.1 * rot₀‖ : ℝ) : ℂ)), Complex.norm_mul_exp_arg_mul_I,
      mul_assoc, mul_comm rot₀, hrot_inv, mul_one]
  have hmaps_inv : MapsTo invF V_cod U_dom := by
    intro w hw
    have hw_ne : w.1 * rot₀ ≠ 0 := by
      intro h0
      have hw' : 0 < (w.1 * rot₀).re := hw
      rw [h0, Complex.zero_re] at hw'
      exact lt_irrefl 0 hw'
    have harg_abs : |(w.1 * rot₀).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    dsimp [U_dom, invF]
    rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hd_pos,
      abs_of_pos (mul_pos two_pos Real.pi_pos), div_lt_iff₀ (mul_pos two_pos Real.pi_pos)]
    calc (d : ℝ) * |(w.1 * rot₀).arg|
      _ < (d : ℝ) * (Real.pi / 2) := mul_lt_mul_of_pos_left harg_abs hd_pos
      _ = (d : ℝ) / 4 * (2 * Real.pi) := by ring
  have hcont_inv : ContinuousOn invF V_cod := by
    refine ContinuousOn.prodMk ?_
      (((continuous_norm.comp continuous_subtype_val).subtype_mk _).continuousOn)
    refine continuousOn_const.add ((continuousOn_const.mul ?_).div_const _)
    intro w hw
    exact ((Complex.continuousAt_arg (by
      rw [Complex.mem_slitPlane_iff]; exact Or.inl hw)).comp
      (continuous_subtype_val.mul continuous_const).continuousAt).continuousWithinAt
  refine ⟨{ toFun := toF
            invFun := invF
            source := U_dom
            target := V_cod
            map_source' := hmaps_to
            map_target' := hmaps_inv
            left_inv' := hleft
            right_inv' := hright
            open_source := hU_open
            open_target := hV_open
            continuousOn_toFun :=
              ((continuous_annulusScaledCover r_minus r_plus d).subtype_mk _).continuousOn
            continuousOn_invFun := hcont_inv }, hq₀_U, rfl⟩

/-- Pulling back a covering map `p : Y → X` along a continuous map `π : Q → X` yields a covering
map `pr₂ : {yq : Y × Q | p yq.1 = π yq.2} → Q`. -/
private lemma isCoveringMap_pullback_snd {Y X Q : Type*}
    [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace Q]
    {p : Y → X} (hp : IsCoveringMap p) {π : Q → X} (hπ : Continuous π) :
    IsCoveringMap (fun yq : ↥{yq : Y × Q | p yq.1 = π yq.2} ↦ yq.1.2) := by
  intro q₀
  obtain ⟨hdisc, U, hπU, hU_open, hpU_open, H, hH⟩ := hp (π q₀)
  let V : Set Q := π ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage hπ
  have hq₀_V : q₀ ∈ V := hπU
  let pr₂ : ↥{yq : Y × Q | p yq.1 = π yq.2} → Q := fun yq ↦ yq.1.2
  have hpr₂_cont : Continuous pr₂ := continuous_snd.comp continuous_subtype_val
  let H_pb : pr₂ ⁻¹' V ≃ₜ V × (p ⁻¹' {π q₀}) :=
    { toFun := fun e ↦
        (⟨e.1.1.2, e.2⟩,
          (H ⟨e.1.1.1, show p e.1.1.1 ∈ U by rw [e.1.2]; exact e.2⟩).2)
      invFun := fun vi ↦
        ⟨⟨⟨(H.symm (⟨π vi.1.1, vi.1.2⟩, vi.2)).1, vi.1.1⟩, by
          have h1 := hH (H.symm (⟨π vi.1.1, vi.1.2⟩, vi.2))
          rw [H.apply_symm_apply] at h1
          exact h1.symm⟩, vi.1.2⟩
      left_inv := fun e ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · dsimp only
          have h1 : (H ⟨e.1.1.1, show p e.1.1.1 ∈ U by rw [e.1.2]; exact e.2⟩).1 =
              ⟨π e.1.1.2, e.2⟩ :=
            Subtype.ext ((hH _).trans e.1.2)
          have h2 : H.symm (⟨π e.1.1.2, e.2⟩,
              (H ⟨e.1.1.1, show p e.1.1.1 ∈ U by rw [e.1.2]; exact e.2⟩).2) =
              ⟨e.1.1.1, show p e.1.1.1 ∈ U by rw [e.1.2]; exact e.2⟩ := by
            rw [← h1, H.symm_apply_apply]
          exact congrArg Subtype.val h2
        · rfl
      right_inv := fun vi ↦ by
        apply Prod.ext
        · exact Subtype.ext rfl
        · dsimp only
          have h1 : H ⟨(H.symm (⟨π vi.1.1, vi.1.2⟩, vi.2)).1, _⟩ =
              (⟨π vi.1.1, vi.1.2⟩, vi.2) := H.apply_symm_apply _
          exact congrArg Prod.snd h1
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_snd.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        · exact continuous_snd.comp (H.continuous.comp
            ((continuous_fst.comp
              (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
      continuous_invFun := by
        have hcomp : Continuous fun vi : ↥V × (p ⁻¹' {π q₀}) ↦
            H.symm (⟨π vi.1.1, vi.1.2⟩, vi.2) :=
          H.symm.continuous.comp
            (((hπ.comp continuous_subtype_val).subtype_mk _).prodMap continuous_id)
        exact (((continuous_subtype_val.comp hcomp).prodMk
          (continuous_subtype_val.comp continuous_fst)).subtype_mk _).subtype_mk _ }
  have hev_fib : IsEvenlyCovered pr₂ q₀ (p ⁻¹' {π q₀}) :=
    ⟨hdisc, V, hq₀_V, hV_open, hV_open.preimage hpr₂_cont, H_pb, fun _ ↦ rfl⟩
  let hfib_homeo : (p ⁻¹' {π q₀}) ≃ₜ (pr₂ ⁻¹' {q₀}) :=
    { toFun := fun y ↦ ⟨⟨(y.1, q₀), y.2⟩, rfl⟩
      invFun := fun e ↦ ⟨e.1.1.1, e.1.2.trans (congrArg π e.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun e ↦ Subtype.ext (Subtype.ext (Prod.ext rfl e.2.symm))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact hev_fib.of_fiber_homeomorph hfib_homeo

/-- If `σ : Q → Y` is continuous and `p ∘ σ = π` with `p, π` local homeomorphisms, then `σ` is a
local homeomorphism. -/
private lemma isLocalHomeomorph_of_comp_eq {Q Y X : Type*}
    [TopologicalSpace Q] [TopologicalSpace Y] [TopologicalSpace X]
    {σ : Q → Y} (hσ : Continuous σ) {p : Y → X} (hp : IsLocalHomeomorph p)
    {π : Q → X} (hπ : IsLocalHomeomorph π) (hcomp : p ∘ σ = π) :
    IsLocalHomeomorph σ := by
  intro q₀
  obtain ⟨ep, hσq₀, hep⟩ := hp (σ q₀)
  obtain ⟨eπ, hq₀, heπ⟩ := hπ q₀
  let U : Set Q := eπ.source ∩ σ ⁻¹' ep.source
  let V₀ : Set Y := ep.source ∩ ep ⁻¹' eπ.target
  have hU_open : IsOpen U := eπ.open_source.inter (ep.open_source.preimage hσ)
  have hV₀_open : IsOpen V₀ := ep.continuousOn.isOpen_inter_preimage ep.open_source eπ.open_target
  have hinv_cont₀ : ContinuousOn (eπ.symm ∘ ep) V₀ :=
    eπ.continuousOn_symm.comp (ep.continuousOn.mono inter_subset_left) fun _ hy ↦ hy.2
  let V : Set Y := V₀ ∩ (eπ.symm ∘ ep) ⁻¹' U
  have hV_open : IsOpen V := hinv_cont₀.isOpen_inter_preimage hV₀_open hU_open
  have hmaps_to : MapsTo σ U V := by
    rintro q ⟨hqπ, hqσ⟩
    have h1 : ep (σ q) = eπ q := by
      rw [← congrFun hep (σ q)]
      change (p ∘ σ) q = eπ q
      rw [congrFun hcomp q, congrFun heπ q]
    have hqV₀ : σ q ∈ V₀ := ⟨hqσ, show ep (σ q) ∈ eπ.target by rw [h1]; exact eπ.map_source hqπ⟩
    refine ⟨hqV₀, ?_⟩
    change eπ.symm (ep (σ q)) ∈ U
    rw [h1, eπ.left_inv hqπ]
    exact ⟨hqπ, hqσ⟩
  have hmaps_inv : MapsTo (eπ.symm ∘ ep) V U := fun _ hy ↦ hy.2
  have hleft : LeftInvOn (eπ.symm ∘ ep) σ U := by
    rintro q ⟨hqπ, _⟩
    change eπ.symm (ep (σ q)) = q
    rw [← congrFun hep (σ q)]
    change eπ.symm ((p ∘ σ) q) = q
    rw [congrFun hcomp q, congrFun heπ q, eπ.left_inv hqπ]
  have hright : RightInvOn (eπ.symm ∘ ep) σ V := by
    rintro y ⟨⟨hyp, hyπ⟩, ⟨_, hσ_src⟩⟩
    apply ep.injOn hσ_src hyp
    rw [← congrFun hep _]
    change (p ∘ σ) ((eπ.symm ∘ ep) y) = ep y
    rw [congrFun hcomp ((eπ.symm ∘ ep) y), congrFun heπ ((eπ.symm ∘ ep) y)]
    dsimp [Function.comp]
    exact eπ.right_inv hyπ
  refine ⟨{ toFun := σ
            invFun := eπ.symm ∘ ep
            source := U
            target := V
            map_source' := hmaps_to
            map_target' := hmaps_inv
            left_inv' := hleft
            right_inv' := hright
            open_source := hU_open
            open_target := hV_open
            continuousOn_toFun := hσ.continuousOn
            continuousOn_invFun := hinv_cont₀.mono inter_subset_left }, ⟨hq₀, hσq₀⟩, rfl⟩

/-- Every point $w \in \mathbb{C}$ has finite preimage under $H_{K,\theta,c}^m$. -/
private lemma finite_preimage_iterate_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ)
    (w : ℂ) : (((qrQuad K θ c)^[m]) ⁻¹' {w}).Finite := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    obtain ⟨u, hu⟩ := IsAlgClosed.isSquare (w - c)
    let e_st := stretchHomeomorph (zero_lt_one.trans hK) θ
    have hpre1 : qrQuad K θ c ⁻¹' {w} ⊆ {e_st.symm u, e_st.symm (-u)} := by
      intro z hz
      have hz' : qrQuad K θ c z = w := hz
      have hsq : (e_st z) ^ 2 = u ^ 2 := by
        change (stretchMap K θ z) ^ 2 = u ^ 2
        rw [qrQuad_apply, quadPoly_apply] at hz'
        linear_combination hz' + hu - sq u
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · left; exact e_st.injective (by rwa [e_st.apply_symm_apply])
      · right; exact e_st.injective (by rwa [e_st.apply_symm_apply])
    have hsub : ((qrQuad K θ c)^[m + 1]) ⁻¹' {w} ⊆
        (((qrQuad K θ c)^[m]) ⁻¹' {e_st.symm u}) ∪
          (((qrQuad K θ c)^[m]) ⁻¹' {e_st.symm (-u)}) := by
      rw [Function.iterate_succ', preimage_comp]
      intro z hz
      rcases hpre1 hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    exact ((ih (e_st.symm u)).union (ih (e_st.symm (-u)))).subset hsub

/-- Connectedness of the planar open annulus $\{w \in \mathbb{C} : r_- < \|w\| < r_+\}$ for
$0 \le r_- < r_+$. -/
private lemma isConnected_annulus {r_minus r_plus : ℝ} (hr_nn : 0 ≤ r_minus)
    (hr_lt : r_minus < r_plus) :
    IsConnected {w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus} := by
  let Q := ℝ × Set.Ioo r_minus r_plus
  have _ : ConnectedSpace (Set.Ioo r_minus r_plus) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo hr_lt)
  have hQ_conn : IsConnected (univ : Set Q) := isConnected_univ
  have himg : {w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus} =
      Subtype.val '' ((fun q : Q ↦
        (⟨annulusScaledCover r_minus r_plus 1 q,
          mem_annulus_annulusScaledCover hr_nn 1 q⟩ :
          ↥{w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus})) '' univ) := by
    rw [image_univ, (surjective_annulusScaledCover hr_nn le_rfl).range_eq, image_univ,
      Subtype.range_coe]
  rw [himg]
  exact ((hQ_conn.image _
    ((continuous_annulusScaledCover r_minus r_plus 1).subtype_mk _).continuousOn).image
    Subtype.val continuous_subtype_val.continuousOn)

/-- Any connected covering space `W_V` of the planar annulus `A_ann = {w | r_- < ‖w‖ < r_+}` with
finite fibers is homeomorphic to `A_ann` via a map `Φ : ↥A_ann ≃ₜ W_V` satisfying
`p (Φ w) = (w / ‖w‖) ^ d * ‖w‖` (in particular, `Φ '' {w | ‖w‖ = 1} = p ⁻¹' {w | ‖w‖ = 1}`). -/
private lemma annulus_covering_component_homeomorph
    {W_V : Type*} [TopologicalSpace W_V] [ConnectedSpace W_V] [Nonempty W_V]
    {r_minus r_plus : ℝ} (hr_minus : 0 < r_minus) (hr_one_lo : r_minus < 1) (hr_one_hi : 1 < r_plus)
    {p : W_V → ↥{w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus}}
    (hp_cov : IsCoveringMap p) (hp_prop : IsProperMap p)
    (hp_fin : ∀ w, (p ⁻¹' {w}).Finite) :
    ∃ (d : ℕ) (Φ : ↥{w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus} ≃ₜ W_V),
      1 ≤ d ∧ Φ '' {w | ‖w.1‖ = 1} = p ⁻¹' {w | ‖w.1‖ = 1} := by
  let A_ann : Set ℂ := {w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus}
  have hA_conn : IsConnected A_ann := isConnected_annulus hr_minus.le (hr_one_lo.trans hr_one_hi)
  have _ : ConnectedSpace ↥A_ann := isConnected_iff_connectedSpace.mp hA_conn
  let Q := ℝ × Set.Ioo r_minus r_plus
  have hQ_conv : Convex ℝ ((Set.univ : Set ℝ) ×ˢ Set.Ioo r_minus r_plus) :=
    convex_univ.prod (convex_Ioo r_minus r_plus)
  have hQ_ne : ((Set.univ : Set ℝ) ×ˢ Set.Ioo r_minus r_plus).Nonempty :=
    Set.univ_nonempty.prod ⟨1, hr_one_lo, hr_one_hi⟩
  have hQ_homeo : Q ≃ₜ ↥((Set.univ : Set ℝ) ×ˢ Set.Ioo r_minus r_plus) :=
    { toFun := fun q ↦ ⟨(q.1, q.2.1), trivial, q.2.2⟩
      invFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  have _ : SimplyConnectedSpace ↥(Set.univ ×ˢ Set.Ioo r_minus r_plus) :=
    (Convex.isSimplyConnected hQ_conv hQ_ne).simplyConnectedSpace
  have _ : SimplyConnectedSpace Q := hQ_homeo.toHomotopyEquiv.simplyConnectedSpace
  have _ : LocallyPathConnectedSpace (Set.Ioo r_minus r_plus) :=
    isOpen_Ioo.locallyPathConnectedSpace
  have _ : LocallyPathConnectedSpace Q := Prod.locallyPathConnectedSpace
  let π₁ : Q → ↥A_ann := fun q ↦
    ⟨annulusScaledCover r_minus r_plus 1 q, mem_annulus_annulusScaledCover hr_minus.le 1 q⟩
  have hπ₁_cont : Continuous π₁ := (continuous_annulusScaledCover r_minus r_plus 1).subtype_mk _
  have hπ₁_loc : IsLocalHomeomorph π₁ := isLocalHomeomorph_annulusScaledCover hr_minus.le le_rfl
  have hπ₁_surj : Function.Surjective π₁ := surjective_annulusScaledCover hr_minus.le le_rfl
  let E := {yq : W_V × Q | p yq.1 = π₁ yq.2}
  let pr₂ : ↥E → Q := fun yq ↦ yq.1.2
  have hpr₂_cov : IsCoveringMap pr₂ := isCoveringMap_pullback_snd hp_cov hπ₁_cont
  have hpr₂_triv := hpr₂_cov.isGloballyTrivial_of_simplyConnectedSpace
  have hex_lift : ∀ (y : W_V) (q₀ : Q), p y = π₁ q₀ →
      ∃ σ : Q → W_V, Continuous σ ∧ p ∘ σ = π₁ ∧ σ q₀ = y := by
    intro y q₀ hyq
    obtain ⟨s, ⟨hs_proj, hs_val⟩, _⟩ :=
      hpr₂_triv.forall_existsUnique_section ⟨(y, q₀), hyq⟩
    refine ⟨fun q ↦ (s q).1.1,
      continuous_fst.comp (continuous_subtype_val.comp s.continuous),
      funext fun q ↦ (s q).2.trans (congrArg π₁ (hs_proj q)), ?_⟩
    exact congrArg (fun e : ↥E ↦ e.1.1) hs_val
  have huniq_lift : ∀ {σ₁ σ₂ : Q → W_V} {q₀ : Q},
      Continuous σ₁ → Continuous σ₂ → p ∘ σ₁ = π₁ → p ∘ σ₂ = π₁ → σ₁ q₀ = σ₂ q₀ → σ₁ = σ₂ := by
    intro σ₁ σ₂ q₀ hσ₁ hσ₂ hp₁ hp₂ heq0
    let s₁ : Q → ↥E := fun q ↦ ⟨(σ₁ q, q), congrFun hp₁ q⟩
    let s₂ : Q → ↥E := fun q ↦ ⟨(σ₂ q, q), congrFun hp₂ q⟩
    have hs_eq : s₁ = s₂ := hpr₂_cov.eq_of_leftInverse_of_apply_eq
      ((hσ₁.prodMk continuous_id).subtype_mk _) ((hσ₂.prodMk continuous_id).subtype_mk _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (Subtype.ext (Prod.ext heq0 rfl))
    exact funext fun q ↦ congrArg (fun e : ↥E ↦ e.1.1) (congrFun hs_eq q)
  have hp_surj : Function.Surjective p := by
    have hclopen : IsClopen (range p) :=
      ⟨hp_prop.isClosedMap.isClosed_range, hp_cov.isLocalHomeomorph.isOpenMap.isOpen_range⟩
    rw [← range_eq_univ]
    exact hclopen.eq_univ (range_nonempty p)
  let r₁ : Set.Ioo r_minus r_plus := ⟨1, hr_one_lo, hr_one_hi⟩
  let q_base : Q := (0, r₁)
  let Fib := ↥(p ⁻¹' {π₁ q_base})
  have _ : Finite Fib := (hp_fin (π₁ q_base)).to_subtype
  obtain ⟨y₀_w, hy₀_p⟩ := hp_surj (π₁ q_base)
  let y₀ : Fib := ⟨y₀_w, hy₀_p⟩
  choose σ_fib hσ_cont hσ_proj hσ_base using fun y : Fib ↦ hex_lift y.1 q_base y.2
  have hπ₁_shift : ∀ (n : ℤ) (q : Q), π₁ (q.1 + (n : ℝ), q.2) = π₁ q := by
    intro n q
    apply Subtype.ext
    dsimp [π₁, annulusScaledCover]
    have hexp : 2 * Real.pi * Complex.I * (((q.1 + (n : ℝ)) / (1 : ℕ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((q.1 / (1 : ℕ) : ℝ) : ℂ) +
          (n : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let τ : Fib → Fib := fun y ↦ ⟨σ_fib y (1, r₁), by
    have h1 := congrFun (hσ_proj y) (1, r₁)
    dsimp [Function.comp] at h1
    have hshift : π₁ (1, r₁) = π₁ q_base := by
      simpa [q_base] using hπ₁_shift 1 q_base
    exact h1.trans hshift⟩
  have hσ_shift_one : ∀ (y : Fib) (q : Q), σ_fib y (q.1 + 1, q.2) = σ_fib (τ y) q := by
    intro y q
    have h1 : Continuous fun q' : Q ↦ σ_fib y (q'.1 + 1, q'.2) :=
      (hσ_cont y).comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    have h2 : p ∘ (fun q' : Q ↦ σ_fib y (q'.1 + 1, q'.2)) = π₁ := by
      ext q'
      have hq' := congrFun (hσ_proj y) (q'.1 + 1, q'.2)
      dsimp [Function.comp] at hq' ⊢
      rw [hq']
      simpa using congrArg Subtype.val (hπ₁_shift 1 q')
    have h3 : σ_fib y (q_base.1 + 1, q_base.2) = σ_fib (τ y) q_base := by
      rw [hσ_base (τ y)]; simp [q_base, τ]
    exact congrFun (huniq_lift h1 (hσ_cont (τ y)) h2 (hσ_proj (τ y)) h3) q
  have hσ_shift_nat : ∀ (n : ℕ) (y : Fib) (q : Q),
      σ_fib y (q.1 + (n : ℝ), q.2) = σ_fib ((τ^[n]) y) q := by
    intro n
    induction n with
    | zero => intro y q; simp
    | succ n ih =>
      intro y q
      have hadd : q.1 + ((n + 1 : ℕ) : ℝ) = (q.1 + (n : ℝ)) + 1 := by push_cast; ring
      rw [hadd, hσ_shift_one y (q.1 + (n : ℝ), q.2), ih, ← Function.iterate_succ_apply]
  obtain ⟨a, b, hab, heq_ab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (τ^[n]) y₀)
  wlog hlt_ab : a < b generalizing a b with H_wlog
  · exact H_wlog b a hab.symm heq_ab.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) hab.symm)
  let z₀ : Fib := (τ^[a]) y₀
  have hex_per : ∃ k : ℕ, 0 < k ∧ (τ^[k]) z₀ = z₀ := by
    refine ⟨b - a, Nat.sub_pos_of_lt hlt_ab, ?_⟩
    dsimp [z₀]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt_ab.le, heq_ab]
  classical
  let d : ℕ := Nat.find hex_per
  have hd_pos : 0 < d := (Nat.find_spec hex_per).1
  have hd_fix : (τ^[d]) z₀ = z₀ := (Nat.find_spec hex_per).2
  have hd_min : ∀ k : ℕ, 0 < k → (τ^[k]) z₀ = z₀ → d ≤ k := fun k hk hfix ↦
    Nat.find_min' hex_per ⟨hk, hfix⟩
  have hτ_dvd : ∀ n : ℕ, (τ^[n]) z₀ = z₀ ↔ d ∣ n := by
    intro n
    constructor
    · intro hfix
      have hmod_fix : (τ^[n % d]) z₀ = z₀ := by
        have hdecomp := Nat.div_add_mod n d
        have hiter : (τ^[d * (n / d) + n % d]) z₀ = (τ^[n % d]) ((τ^[d * (n / d)]) z₀) := by
          rw [add_comm, Function.iterate_add_apply]
        have hd_mul : ∀ q : ℕ, (τ^[d * q]) z₀ = z₀ := by
          intro q; induction q with
          | zero => rfl
          | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hd_fix]
        rw [← hdecomp, hiter, hd_mul] at hfix
        exact hfix
      by_contra hndvd
      have hpos : 0 < n % d := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      exact absurd (hd_min (n % d) hpos hmod_fix) (not_le.mpr (Nat.mod_lt n hd_pos))
    · rintro ⟨q, rfl⟩
      induction q with
      | zero => rfl
      | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hd_fix]
  let σ₀ : Q → W_V := σ_fib z₀
  have hσ₀_cont : Continuous σ₀ := hσ_cont z₀
  have hσ₀_proj : p ∘ σ₀ = π₁ := hσ_proj z₀
  have hσ₀_loc : IsLocalHomeomorph σ₀ :=
    isLocalHomeomorph_of_comp_eq hσ₀_cont hp_cov.isLocalHomeomorph hπ₁_loc hσ₀_proj
  have hrange_τ : ∀ (n : ℕ) (y : Fib), range (σ_fib ((τ^[n]) y)) = range (σ_fib y) := by
    intro n y
    ext u; constructor
    · rintro ⟨q, rfl⟩; exact ⟨(q.1 + (n : ℝ), q.2), hσ_shift_nat n y q⟩
    · rintro ⟨q, rfl⟩
      refine ⟨(q.1 - (n : ℝ), q.2), ?_⟩
      have hstep := hσ_shift_nat n y (q.1 - (n : ℝ), q.2)
      simp only [sub_add_cancel] at hstep
      exact hstep.symm
  have hσ₀_surj : Function.Surjective σ₀ := by
    intro w
    obtain ⟨q_w, hqw⟩ := hπ₁_surj (p w)
    obtain ⟨σ_w, hσw_cont, hσw_proj, hσw_val⟩ := hex_lift w q_w hqw.symm
    let y_w : Fib := ⟨σ_w q_base, by
      have h1 := congrFun hσw_proj q_base
      dsimp [Function.comp] at h1
      exact h1⟩
    have hσw_eq : σ_w = σ_fib y_w :=
      huniq_lift hσw_cont (hσ_cont y_w) hσw_proj (hσ_proj y_w) (hσ_base y_w).symm
    have hw_in_yw : w ∈ range (σ_fib y_w) := ⟨q_w, hσw_eq ▸ hσw_val⟩
    let O₁ : Set W_V := range σ₀
    let O₂ : Set W_V := ⋃ (y : Fib) (_ : range (σ_fib y) ≠ O₁), range (σ_fib y)
    have hO₁_open : IsOpen O₁ := hσ₀_loc.isOpenMap.isOpen_range
    have hO₂_open : IsOpen O₂ := isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦
      (isLocalHomeomorph_of_comp_eq (hσ_cont y) hp_cov.isLocalHomeomorph hπ₁_loc
        (hσ_proj y)).isOpenMap.isOpen_range
    have hdisj : Disjoint O₁ O₂ := by
      rw [disjoint_left]
      rintro x ⟨q₁, rfl⟩ hx₂
      simp only [O₂, mem_iUnion, mem_range] at hx₂
      rcases hx₂ with ⟨y, hne, q₂, hq₂⟩
      have hp_eq : π₁ q₂ = π₁ q₁ := by
        have h1 := congrFun (hσ_proj y) q₂
        have h2 := congrFun hσ₀_proj q₁
        dsimp [Function.comp] at h1 h2
        rw [← h1, ← h2, hq₂]
      have hr_eq : q₂.2 = q₁.2 := by
        have hn := congrArg (fun u : ↥A_ann ↦ ‖u.1‖) hp_eq
        dsimp [π₁] at hn
        rw [norm_annulusScaledCover hr_minus.le, norm_annulusScaledCover hr_minus.le] at hn
        exact Subtype.ext hn
      have hval := congrArg Subtype.val hp_eq
      dsimp [π₁, annulusScaledCover] at hval
      rw [hr_eq] at hval
      have hr_ne : ((q₁.2.1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hr_minus.trans q₁.2.2.1).ne'
      have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((q₂.1 / (1 : ℕ) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((q₁.1 / (1 : ℕ) : ℝ) : ℂ)) :=
        mul_left_cancel₀ hr_ne hval
      obtain ⟨m_int, hm_int⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hx_diff : q₂.1 - q₁.1 = (m_int : ℝ) := by
        have him := congrArg Complex.im hm_int
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im, Nat.cast_one, div_one,
          mul_zero, zero_mul, sub_zero, add_zero] at him
        norm_num at him
        have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        linarith [mul_right_cancel₀ hpi
          (show q₂.1 * (2 * Real.pi) = (q₁.1 + (m_int : ℝ)) * (2 * Real.pi) by linarith)]
      rcases le_total 0 m_int with hm_nn | hm_np
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nn
        have hq₂_eq : q₂ = (q₁.1 + (n : ℝ), q₁.2) :=
          Prod.ext (by dsimp only; push_cast at hx_diff; linarith) hr_eq
        rw [hq₂_eq, hσ_shift_nat] at hq₂
        have hσ_eq : σ_fib ((τ^[n]) y) = σ₀ :=
          huniq_lift (hσ_cont _) hσ₀_cont (hσ_proj _) hσ₀_proj hq₂
        exact hne ((hrange_τ n y).symm.trans (congrArg range hσ_eq))
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm_np)
        have hm_eq : m_int = -(n : ℤ) := by omega
        have hq₁_eq : q₁ = (q₂.1 + (n : ℝ), q₂.2) :=
          Prod.ext (by dsimp only; rw [hm_eq] at hx_diff; push_cast at hx_diff; linarith) hr_eq.symm
        dsimp [σ₀] at hq₂
        rw [hq₁_eq, hσ_shift_nat] at hq₂
        have hσ_eq : σ_fib y = σ_fib ((τ^[n]) z₀) :=
          huniq_lift (hσ_cont y) (hσ_cont _) (hσ_proj y) (hσ_proj _) hq₂
        exact hne ((congrArg range hσ_eq).trans (hrange_τ n z₀))
    have hcov : O₁ ∪ O₂ = univ := by
      ext u
      simp only [mem_union, mem_univ, iff_true]
      obtain ⟨q_u, hqu⟩ := hπ₁_surj (p u)
      obtain ⟨σ_u, hσu_cont, hσu_proj, hσu_val⟩ := hex_lift u q_u hqu.symm
      let y_u : Fib := ⟨σ_u q_base, by
        have h1 := congrFun hσu_proj q_base
        dsimp [Function.comp] at h1
        exact h1⟩
      have hσu_eq : σ_u = σ_fib y_u :=
        huniq_lift hσu_cont (hσ_cont y_u) hσu_proj (hσ_proj y_u) (hσ_base y_u).symm
      have hu_mem : u ∈ range (σ_fib y_u) := ⟨q_u, hσu_eq ▸ hσu_val⟩
      by_cases hsame : range (σ_fib y_u) = O₁
      · exact Or.inl (hsame ▸ hu_mem)
      · right; simp only [O₂, mem_iUnion]; exact ⟨y_u, hsame, hu_mem⟩
    have hO₂_empty : O₂ = ∅ := by
      by_contra hne2
      obtain ⟨u₂, hu₂⟩ := nonempty_iff_ne_empty.mpr hne2
      have hsub := isPreconnected_univ.subset_or_subset hO₁_open hO₂_open hdisj
        (hcov.symm ▸ Subset.rfl)
      rcases hsub with h1 | h2
      · exact disjoint_left.mp hdisj (h1 (mem_univ u₂)) hu₂
      · exact disjoint_left.mp hdisj ⟨q_base, rfl⟩ (h2 (mem_univ (σ₀ q_base)))
    have hw_cov : w ∈ O₁ ∪ O₂ := hcov.symm ▸ mem_univ w
    rw [hO₂_empty, union_empty] at hw_cov
    exact hw_cov
  let π_d : Q → ↥A_ann := fun q ↦
    ⟨annulusScaledCover r_minus r_plus d q, mem_annulus_annulusScaledCover hr_minus.le d q⟩
  have hπd_cont : Continuous π_d := (continuous_annulusScaledCover r_minus r_plus d).subtype_mk _
  have hπd_loc : IsLocalHomeomorph π_d := isLocalHomeomorph_annulusScaledCover hr_minus.le hd_pos
  have hπd_surj : Function.Surjective π_d := surjective_annulusScaledCover hr_minus.le hd_pos
  have hfib_eq : ∀ q₁ q₂ : Q, π_d q₁ = π_d q₂ ↔ σ₀ q₁ = σ₀ q₂ := by
    intro q₁ q₂
    have hnorm_iff : π_d q₁ = π_d q₂ → q₁.2 = q₂.2 := by
      intro heq
      have hn := congrArg (fun w : ↥A_ann ↦ ‖w.1‖) heq
      dsimp [π_d] at hn
      rw [norm_annulusScaledCover hr_minus.le, norm_annulusScaledCover hr_minus.le] at hn
      exact Subtype.ext hn
    constructor
    · intro heq
      have hr_eq : q₁.2 = q₂.2 := hnorm_iff heq
      have hval := congrArg Subtype.val heq
      dsimp [π_d, annulusScaledCover] at hval
      rw [hr_eq] at hval
      have hr_ne : ((q₂.2.1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hr_minus.trans q₂.2.2.1).ne'
      have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((q₁.1 / (d : ℝ) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((q₂.1 / (d : ℝ) : ℝ) : ℂ)) :=
        mul_left_cancel₀ hr_ne hval
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      obtain ⟨k, hk⟩ := hexp_eq
      have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hx_diff : q₁.1 - q₂.1 = (k : ℝ) * (d : ℝ) := by
        have hre := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero] at hre
        norm_num at hre
        field_simp [Real.pi_ne_zero, hd_pos_r.ne'] at hre ⊢
        linarith
      rcases le_total 0 k with hk_nn | hk_np
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
        have hq₁ : q₁ = (q₂.1 + ((n * d : ℕ) : ℝ), q₂.2) :=
          Prod.ext (by dsimp only; push_cast at hx_diff ⊢; linarith) hr_eq
        dsimp [σ₀]
        rw [hq₁, hσ_shift_nat, (hτ_dvd (n * d)).mpr ⟨n, mul_comm n d⟩]
      · have hk_neg_nn : 0 ≤ -k := neg_nonneg.mpr hk_np
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk_neg_nn
        have hk_eq : k = -(n : ℤ) := by omega
        have hq₂ : q₂ = (q₁.1 + ((n * d : ℕ) : ℝ), q₁.2) :=
          Prod.ext (by dsimp only; rw [hk_eq] at hx_diff; push_cast at hx_diff ⊢; linarith)
            hr_eq.symm
        dsimp [σ₀]
        rw [hq₂, hσ_shift_nat, (hτ_dvd (n * d)).mpr ⟨n, mul_comm n d⟩]
    · intro heq
      have hp_eq : π₁ q₁ = π₁ q₂ := by
        have h1 := congrFun hσ₀_proj q₁
        have h2 := congrFun hσ₀_proj q₂
        dsimp [Function.comp] at h1 h2
        rw [← h1, ← h2, heq]
      have hr_eq : q₁.2 = q₂.2 := by
        have hn := congrArg (fun w : ↥A_ann ↦ ‖w.1‖) hp_eq
        dsimp [π₁] at hn
        rw [norm_annulusScaledCover hr_minus.le, norm_annulusScaledCover hr_minus.le] at hn
        exact Subtype.ext hn
      have hval := congrArg Subtype.val hp_eq
      dsimp [π₁, annulusScaledCover] at hval
      rw [hr_eq] at hval
      have hr_ne : ((q₂.2.1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hr_minus.trans q₂.2.2.1).ne'
      have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((q₁.1 / (1 : ℕ) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((q₂.1 / (1 : ℕ) : ℝ) : ℂ)) :=
        mul_left_cancel₀ hr_ne hval
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      obtain ⟨m_int, hm_int⟩ := hexp_eq
      have hx_diff : q₁.1 - q₂.1 = (m_int : ℝ) := by
        have him := congrArg Complex.im hm_int
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im, Nat.cast_one, div_one,
          mul_zero, zero_mul, sub_zero, add_zero] at him
        norm_num at him
        have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        linarith [mul_right_cancel₀ hpi
          (show q₁.1 * (2 * Real.pi) = (q₂.1 + (m_int : ℝ)) * (2 * Real.pi) by linarith)]
      have hdvd_d : ∃ k : ℤ, m_int = k * (d : ℤ) := by
        rcases le_total 0 m_int with hm_nn | hm_np
        · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nn
          have hq₁ : q₁ = (q₂.1 + (n : ℝ), q₂.2) :=
            Prod.ext (by dsimp only; push_cast at hx_diff; linarith) hr_eq
          dsimp [σ₀] at heq
          rw [hq₁, hσ_shift_nat] at heq
          have hσ_eq : σ_fib (τ^[n] z₀) = σ_fib z₀ :=
            huniq_lift (hσ_cont _) (hσ_cont z₀) (hσ_proj _) (hσ_proj z₀) heq
          have hfix : (τ^[n]) z₀ = z₀ :=
            Subtype.ext ((hσ_base _).symm.trans ((congrFun hσ_eq q_base).trans (hσ_base _)))
          obtain ⟨q_nat, rfl⟩ := (hτ_dvd n).mp hfix
          exact ⟨(q_nat : ℤ), by push_cast; ring⟩
        · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm_np)
          have hm_eq : m_int = -(n : ℤ) := by omega
          have hq₂ : q₂ = (q₁.1 + (n : ℝ), q₁.2) :=
            Prod.ext (by dsimp only; rw [hm_eq] at hx_diff; push_cast at hx_diff; linarith)
              hr_eq.symm
          dsimp [σ₀] at heq
          rw [hq₂, hσ_shift_nat] at heq
          have hσ_eq : σ_fib (τ^[n] z₀) = σ_fib z₀ :=
            huniq_lift (hσ_cont _) (hσ_cont z₀) (hσ_proj _) (hσ_proj z₀) heq.symm
          have hfix : (τ^[n]) z₀ = z₀ :=
            Subtype.ext ((hσ_base _).symm.trans ((congrFun hσ_eq q_base).trans (hσ_base _)))
          obtain ⟨q_nat, rfl⟩ := (hτ_dvd n).mp hfix
          exact ⟨-(q_nat : ℤ), by rw [hm_eq]; push_cast; ring⟩
      obtain ⟨k, rfl⟩ := hdvd_d
      apply Subtype.ext
      dsimp [π_d, annulusScaledCover]
      rw [hr_eq]
      congr 1
      have hd_ne_c : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hexp_d : 2 * Real.pi * Complex.I * ((q₁.1 / (d : ℝ) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * ((q₂.1 / (d : ℝ) : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) := by
        have hq1_eq : q₁.1 = q₂.1 + (k : ℝ) * (d : ℝ) := by push_cast at hx_diff; linarith
        rw [hq1_eq]; push_cast
        have hcancel : ((k : ℂ) * ((d : ℕ) : ℂ)) / ((d : ℕ) : ℂ) = (k : ℂ) :=
          mul_div_cancel_right₀ (k : ℂ) hd_ne_c
        rw [add_div, hcancel]
        ring
      rw [hexp_d, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let Φ_fun : ↥A_ann → W_V := fun w ↦ σ₀ (Function.surjInv hπd_surj w)
  have hΦ_eq : ∀ q : Q, Φ_fun (π_d q) = σ₀ q := fun q ↦
    (hfib_eq _ q).mp (Function.surjInv_eq hπd_surj (π_d q))
  have hΦ_bij : Function.Bijective Φ_fun := by
    refine ⟨fun w₁ w₂ heq ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨q₁, rfl⟩ := hπd_surj w₁
      obtain ⟨q₂, rfl⟩ := hπd_surj w₂
      rw [hΦ_eq, hΦ_eq] at heq
      exact (hfib_eq q₁ q₂).mpr heq
    · obtain ⟨q, rfl⟩ := hσ₀_surj y
      exact ⟨π_d q, hΦ_eq q⟩
  have hπd_quot : Topology.IsQuotientMap π_d :=
    hπd_loc.isOpenMap.isQuotientMap hπd_cont hπd_surj
  have hΦ_cont : Continuous Φ_fun := by
    rw [hπd_quot.continuous_iff]
    exact hσ₀_cont.congr fun q ↦ (hΦ_eq q).symm
  have hΦ_open : IsOpenMap Φ_fun := by
    intro U hU
    have himg : Φ_fun '' U = σ₀ '' (π_d ⁻¹' U) := by
      ext y; constructor
      · rintro ⟨w, hwU, rfl⟩
        obtain ⟨q, rfl⟩ := hπd_surj w
        exact ⟨q, hwU, (hΦ_eq q).symm⟩
      · rintro ⟨q, hqU, rfl⟩
        exact ⟨π_d q, hqU, hΦ_eq q⟩
    rw [himg]
    exact hσ₀_loc.isOpenMap _ (hU.preimage hπd_cont)
  let Φ : ↥A_ann ≃ₜ W_V :=
    { toEquiv := Equiv.ofBijective Φ_fun hΦ_bij
      continuous_toFun := hΦ_cont
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        have hpre : (Equiv.ofBijective Φ_fun hΦ_bij).invFun ⁻¹' U = Φ_fun '' U := by
          ext y
          rcases hΦ_bij.2 y with ⟨w, rfl⟩
          change Function.surjInv hΦ_bij.2 (Φ_fun w) ∈ U ↔ Φ_fun w ∈ Φ_fun '' U
          rw [Function.leftInverse_surjInv hΦ_bij w]
          exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨w', hw', heq⟩ ↦ hΦ_bij.1 heq ▸ hw'⟩
        rw [hpre]
        exact hΦ_open U hU }
  refine ⟨d, Φ, hd_pos, ?_⟩
  ext y; constructor
  · rintro ⟨w, hw1, rfl⟩
    obtain ⟨q, rfl⟩ := hπd_surj w
    change ‖(p (Φ_fun (π_d q))).1‖ = 1
    rw [hΦ_eq]
    have hp_val : p (σ₀ q) = π₁ q := congrFun hσ₀_proj q
    rw [hp_val]
    have hw1' : ‖(π_d q).1‖ = 1 := hw1
    dsimp [π₁, π_d] at hw1' ⊢
    rw [norm_annulusScaledCover hr_minus.le] at hw1' ⊢
    exact hw1'
  · intro hy1
    obtain ⟨w, rfl⟩ := Φ.surjective y
    refine ⟨w, ?_, rfl⟩
    obtain ⟨q, rfl⟩ := hπd_surj w
    change ‖(p (Φ_fun (π_d q))).1‖ = 1 at hy1
    rw [hΦ_eq] at hy1
    have hp_val : p (σ₀ q) = π₁ q := congrFun hσ₀_proj q
    rw [hp_val] at hy1
    have hy1' : ‖(π₁ q).1‖ = 1 := hy1
    change ‖(π_d q).1‖ = 1
    dsimp [π₁, π_d] at hy1' ⊢
    rw [norm_annulusScaledCover hr_minus.le] at hy1' ⊢
    exact hy1'

/-! ### 2. Connected Components of Preimages of Jordan Curves under $H_{K,\theta,c}^m$ -/

private lemma isOpenMap_iterate_qrQuad_aux {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ) :
    IsOpenMap ((qrQuad K θ c)^[m]) := by
  induction m with
  | zero => exact IsOpenMap.id
  | succ m ih =>
    rw [Function.iterate_succ']
    have hsq : IsOpenMap (fun z : ℂ ↦ z ^ 2) := by
      rw [isOpenMap_iff_nhds_le]; intro z
      by_cases hz : z = 0
      · subst hz; rw [zero_pow (by norm_num)]; intro U hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
          (show (fun z : ℂ ↦ z ^ 2) ⁻¹' U ∈ 𝓝 0 from hU)
        refine Metric.mem_nhds_iff.mpr ⟨ε ^ 2, sq_pos_of_pos hε, fun w hw ↦ ?_⟩
        obtain ⟨u, hu⟩ := IsAlgClosed.isSquare w
        rw [hu, ← sq, Metric.mem_ball, dist_zero_right, norm_pow] at hw
        have hu' : ‖u‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le hw
        rw [hu, ← sq]; exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hu')
      · have hderiv : HasStrictDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
          simpa using hasStrictDerivAt_pow 2 z
        exact (hderiv.map_nhds_eq (mul_ne_zero (by norm_num) hz)).ge
    have hopen : IsOpenMap (qrQuad K θ c) :=
      ((Homeomorph.addRight c).isOpenMap.comp hsq).comp
        (stretchHomeomorph (zero_lt_one.trans hK) θ).isOpenMap
    exact hopen.comp ih

/-- Every connected component of `(H_{K,θ,c}^m)⁻¹(C)` for a Jordan curve `C` disjoint from the
critical values `{(H_{K,θ,c})^{j+1}(0) : j < m}` is itself a Jordan curve `K_comp` mapping onto
`C`, with `H_{K,θ,c}^m(jordanInside K_comp) = jordanInside C`. -/
theorem isJordanCurve_component_preimage_jordanCurve {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    (m : ℕ) {C : Set ℂ} (hC : IsJordanCurve C)
    (hcrit : ∀ j < m, (qrQuad K θ c)^[j + 1] 0 ∉ C)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ((qrQuad K θ c)^[m]) ⁻¹' C) :
    let K_comp := connectedComponentIn (((qrQuad K θ c)^[m]) ⁻¹' C) z₀
    IsJordanCurve K_comp ∧
      ((qrQuad K θ c)^[m]) '' K_comp = C ∧
      ((qrQuad K θ c)^[m]) '' jordanInside K_comp = jordanInside C := by
  intro K_comp
  obtain ⟨e, he_sph, _, _⟩ := hC.exists_homeomorph_image_sphere
  let S_crit : Finset ℂ := (Finset.range m).image fun j ↦ (qrQuad K θ c)^[j + 1] 0
  have hS_disj : ∀ v ∈ S_crit, ‖e.symm v‖ ≠ 1 := by
    intro v hv hnorm
    rw [Finset.mem_image] at hv
    rcases hv with ⟨j, hj, rfl⟩
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hvC : (qrQuad K θ c)^[j + 1] 0 ∈ C := by
      rw [← he_sph]
      refine ⟨e.symm ((qrQuad K θ c)^[j + 1] 0), ?_, e.apply_symm_apply _⟩
      rw [Metric.mem_sphere, dist_zero_right]; exact hnorm
    exact hcrit j hj_lt hvC
  let δ : ℝ := if h : S_crit.Nonempty then
    min (1 / 2) (S_crit.inf' h fun v ↦ |‖e.symm v‖ - 1|) else 1 / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with h
    · refine lt_min (by norm_num) ?_
      rw [Finset.lt_inf'_iff]
      intro v hv
      exact abs_pos.mpr (sub_ne_zero.mpr (hS_disj v hv))
    · norm_num
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp [δ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  let r_minus : ℝ := 1 - δ / 2
  let r_plus : ℝ := 1 + δ / 2
  have hr_minus_pos : 0 < r_minus := by dsimp [r_minus]; linarith
  have hr_one_lo : r_minus < 1 := by dsimp [r_minus]; linarith
  have hr_one_hi : 1 < r_plus := by dsimp [r_plus]; linarith
  let A_ann : Set ℂ := {w : ℂ | r_minus < ‖w‖ ∧ ‖w‖ < r_plus}
  let V : Set ℂ := e '' A_ann
  have hA_open : IsOpen A_ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have _ : LocallyCompactSpace ↥A_ann := hA_open.locallyCompactSpace
  have hA_conn : IsConnected A_ann :=
    isConnected_annulus hr_minus_pos.le (hr_one_lo.trans hr_one_hi)
  have _ : ConnectedSpace ↥A_ann := isConnected_iff_connectedSpace.mp hA_conn
  have hV_open : IsOpen V := e.isOpenMap A_ann hA_open
  have hCV : C ⊆ V := by
    rw [← he_sph]
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hw
    exact ⟨w, ⟨by linarith, by linarith⟩, rfl⟩
  have hV_reg : ∀ w ∈ V, ∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ w := by
    rintro _ ⟨u, hu, rfl⟩ j hj heq
    have hv_mem : (qrQuad K θ c)^[j + 1] 0 ∈ S_crit :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    have hne : S_crit.Nonempty := ⟨_, hv_mem⟩
    have hle : δ ≤ |‖e.symm ((qrQuad K θ c)^[j + 1] 0)‖ - 1| := by
      dsimp [δ]
      split_ifs
      exact (min_le_right _ _).trans (Finset.inf'_le _ hv_mem)
    rw [heq, e.symm_apply_apply] at hle
    rcases hu with ⟨hu_lo, hu_hi⟩
    dsimp [r_minus, r_plus] at hu_lo hu_hi
    have habs : |‖u‖ - 1| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  let f : ℂ → ℂ := (qrQuad K θ c)^[m]
  have hf_cont : Continuous f := (continuous_qrQuad K θ c).iterate m
  have hf_prop : IsProperMap f := isProperMap_iterate_qrQuad hK θ c m
  have hf_open : IsOpenMap f := isOpenMap_iterate_qrQuad_aux hK θ c m
  let W_all : Set ℂ := f ⁻¹' V
  have hW_all_open : IsOpen W_all := hV_open.preimage hf_cont
  have hz₀_W : z₀ ∈ W_all := hCV hz₀
  let W_V : Set ℂ := connectedComponentIn W_all z₀
  have hWV_open : IsOpen W_V := hW_all_open.connectedComponentIn
  have hWV_conn : IsConnected W_V := ⟨⟨z₀, mem_connectedComponentIn hz₀_W⟩,
    isPreconnected_connectedComponentIn⟩
  have _ : ConnectedSpace W_V := isConnected_iff_connectedSpace.mp hWV_conn
  have _ : Nonempty W_V := ⟨⟨z₀, mem_connectedComponentIn hz₀_W⟩⟩
  have hWV_sub : W_V ⊆ W_all := connectedComponentIn_subset W_all z₀
  have hWV_closed_in : IsClosed {x : W_all | x.1 ∈ W_V} := by
    have heq : {x : W_all | x.1 ∈ W_V} = connectedComponent ⟨z₀, hz₀_W⟩ := by
      ext x
      simp only [W_V, connectedComponentIn]
      split_ifs
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [heq]; exact isClosed_connectedComponent
  let p : W_V → ↥A_ann := fun z ↦ ⟨e.symm (f z.1), by
    have hfz : f z.1 ∈ V := hWV_sub z.2
    rcases hfz with ⟨u, hu, hfu⟩
    rw [← hfu, e.symm_apply_apply]
    exact hu⟩
  have hp_cont : Continuous p :=
    (e.symm.continuous.comp (hf_cont.comp continuous_subtype_val)).subtype_mk _
  have hp_loc : IsLocalHomeomorph p := by
    classical
    intro z
    have hreg : z.1 ∈ {w : ℂ | ∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ f w} :=
      fun j hj ↦ hV_reg (f z.1) (hWV_sub z.2) j hj
    obtain ⟨ef, hzef, hef⟩ := isLocalHomeomorphOn_iterate_qrQuad_compl_critVals hK θ c m z.1 hreg
    let U₀ : Set ℂ := W_V ∩ ef.source
    have hU₀_open : IsOpen U₀ := hWV_open.inter ef.open_source
    have hU₀_sub : U₀ ⊆ ef.source := inter_subset_right
    have hefU₀_open : IsOpen (ef '' U₀) := ef.isOpen_image_of_subset_source hU₀_open hU₀_sub
    let U : Set W_V := {x : W_V | x.1 ∈ U₀}
    let V_cod : Set ↥A_ann := {w : ↥A_ann | e w.1 ∈ ef '' U₀}
    have hU_open : IsOpen U := hU₀_open.preimage continuous_subtype_val
    have hVcod_open : IsOpen V_cod :=
      hefU₀_open.preimage (e.continuous.comp continuous_subtype_val)
    have hinv_mem : ∀ w ∈ V_cod, ef.symm (e w.1) ∈ U₀ := by
      rintro w ⟨x, hxU₀, hfx⟩
      rw [← hfx, ef.left_inv (hU₀_sub hxU₀)]
      exact hxU₀
    have hmaps0 : MapsTo (e ∘ Subtype.val) V_cod ef.target := by
      rintro w ⟨x, hxU₀, hfx⟩
      dsimp [Function.comp]; rw [← hfx]
      exact ef.map_source (hU₀_sub hxU₀)
    refine ⟨{ toFun := p
              invFun := fun w ↦ if hw : w ∈ V_cod then
                ⟨ef.symm (e w.1), (hinv_mem w hw).1⟩ else z
              source := U
              target := V_cod
              map_source' := fun x hx ↦ by
                change e (p x).1 ∈ ef '' U₀
                have hefx : f x.1 = ef x.1 := congrFun hef x.1
                dsimp [p]; rw [e.apply_symm_apply, hefx]
                exact ⟨x.1, hx, rfl⟩
              map_target' := fun w hw ↦ by
                change (if hw' : w ∈ V_cod then (⟨ef.symm (e w.1), (hinv_mem w hw').1⟩ : W_V)
                  else z).1 ∈ U₀
                split_ifs
                exact hinv_mem w hw
              left_inv' := fun x hx ↦ by
                have hefx : f x.1 = ef x.1 := congrFun hef x.1
                have hpx : p x ∈ V_cod := by
                  change e (p x).1 ∈ ef '' U₀
                  dsimp [p]; rw [e.apply_symm_apply, hefx]
                  exact ⟨x.1, hx, rfl⟩
                split_ifs
                apply Subtype.ext
                dsimp [p]; rw [e.apply_symm_apply, hefx, ef.left_inv (hU₀_sub hx)]
              right_inv' := fun w hw ↦ by
                split_ifs
                apply Subtype.ext
                dsimp [p]
                rcases hw with ⟨x, hxU₀, hfx⟩
                have hefx : f x = ef x := congrFun hef x
                rw [← hfx, ef.left_inv (hU₀_sub hxU₀), hefx, hfx, e.symm_apply_apply]
              open_source := hU_open
              open_target := hVcod_open
              continuousOn_toFun := hp_cont.continuousOn
              continuousOn_invFun := by
                have hcont_res : Continuous
                    (fun w : ↥V_cod ↦ (⟨ef.symm (e w.1.1), (hinv_mem w.1 w.2).1⟩ : W_V)) :=
                  ((ef.continuousOn_symm.comp (e.continuous.comp
                    continuous_subtype_val).continuousOn hmaps0).domRestrict).subtype_mk _
                have hcont0 : ContinuousOn
                    (fun w : ↥A_ann ↦ if hw : w ∈ V_cod then
                      (⟨ef.symm (e w.1), (hinv_mem w hw).1⟩ : W_V) else z) V_cod := by
                  rw [continuousOn_iff_continuous_domRestrict]
                  exact hcont_res.congr fun w ↦ by
                    dsimp only [Set.domRestrict]
                    split_ifs with hw
                    · rfl
                    · exact absurd w.2 hw
                exact hcont0 }, ⟨z.2, hzef⟩, rfl⟩
  have hp_prop : IsProperMap p := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hp_cont, fun L hL ↦ ?_⟩
    let K_L : Set ℂ := e '' (Subtype.val '' L)
    have hKL_comp : IsCompact K_L := (hL.image continuous_subtype_val).image e.continuous
    have hKL_sub : K_L ⊆ V := by
      rintro _ ⟨_, ⟨w, hwL, rfl⟩, rfl⟩
      exact ⟨w.1, w.2, rfl⟩
    have hf_pre_comp : IsCompact (f ⁻¹' K_L) := hf_prop.isCompact_preimage hKL_comp
    have hpre_eq : Subtype.val '' (p ⁻¹' L) = W_V ∩ f ⁻¹' K_L := by
      ext x; constructor
      · rintro ⟨⟨x, hxWV⟩, hxL, rfl⟩
        refine ⟨hxWV, ⟨(p ⟨x, hxWV⟩).1, ⟨p ⟨x, hxWV⟩, hxL, rfl⟩, ?_⟩⟩
        dsimp [p]; exact e.apply_symm_apply _
      · rintro ⟨hxWV, ⟨w, ⟨w', hw'L, rfl⟩, hfw⟩⟩
        refine ⟨⟨x, hxWV⟩, ?_, rfl⟩
        have hval : e.symm (f x) = w'.1 := by
          rw [← hfw, e.symm_apply_apply]
        have hp_eq : p ⟨x, hxWV⟩ = w' := Subtype.ext hval
        change p ⟨x, hxWV⟩ ∈ L
        rwa [hp_eq]
    have hWV_inter_comp : IsCompact (W_V ∩ f ⁻¹' K_L) := by
      have hsub_Wall : f ⁻¹' K_L ⊆ W_all := preimage_mono hKL_sub
      have hclosed_in_Wall : IsClosed {y : W_all | y.1 ∈ W_V ∩ f ⁻¹' K_L} := by
        have heq : {y : W_all | y.1 ∈ W_V ∩ f ⁻¹' K_L} =
            {y : W_all | y.1 ∈ W_V} ∩ {y : W_all | y.1 ∈ f ⁻¹' K_L} := rfl
        rw [heq]
        exact hWV_closed_in.inter ((hf_pre_comp.isClosed).preimage continuous_subtype_val)
      have hcomp_sub : IsCompact {y : W_all | y.1 ∈ f ⁻¹' K_L} := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have himg : Subtype.val '' {y : W_all | y.1 ∈ f ⁻¹' K_L} = f ⁻¹' K_L := by
          ext y; constructor
          · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
          · intro hy; exact ⟨⟨y, hsub_Wall hy⟩, hy, rfl⟩
        rw [himg]; exact hf_pre_comp
      have hcomp_inter : IsCompact {y : W_all | y.1 ∈ W_V ∩ f ⁻¹' K_L} :=
        hcomp_sub.of_isClosed_subset hclosed_in_Wall fun _ hy ↦ hy.2
      rw [Topology.IsInducing.subtypeVal.isCompact_iff] at hcomp_inter
      have himg : Subtype.val '' {y : W_all | y.1 ∈ W_V ∩ f ⁻¹' K_L} = W_V ∩ f ⁻¹' K_L := by
        ext y; constructor
        · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
        · intro hy; exact ⟨⟨y, hsub_Wall hy.2⟩, hy, rfl⟩
      rwa [himg] at hcomp_inter
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hpre_eq]
    exact hWV_inter_comp
  have hp_fin : ∀ w : ↥A_ann, (p ⁻¹' {w}).Finite := by
    intro w
    have hsub : Subtype.val '' (p ⁻¹' {w}) ⊆ f ⁻¹' {e w.1} := by
      rintro _ ⟨z, hz, rfl⟩
      have hw : p z = w := hz
      have hval : e.symm (f z.1) = w.1 := congrArg Subtype.val hw
      change f z.1 = e w.1
      rw [← hval, e.apply_symm_apply]
    exact ((finite_preimage_iterate_qrQuad hK θ c m (e w.1)).subset hsub).of_finite_image
      Subtype.val_injective.injOn
  have hp_cov : IsCoveringMap p := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    exact IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      (fun z _ ↦ hp_loc z) (fun K _ hK ↦ hp_prop.isCompact_preimage hK)
  obtain ⟨d, Φ, _, hΦ_sph⟩ :=
    annulus_covering_component_homeomorph hr_minus_pos hr_one_lo hr_one_hi hp_cov hp_prop hp_fin
  let S_unit : Set ↥A_ann := {w : ↥A_ann | ‖w.1‖ = 1}
  have hS_unit_jc : IsJordanCurve S_unit := by
    let g_sph : Circle → ↥A_ann := fun u ↦
      ⟨(u : ℂ), by simp [A_ann, hr_one_lo, hr_one_hi]⟩
    have hg_ind : Topology.IsInducing g_sph :=
      Topology.IsInducing.subtypeVal.of_comp_iff.mp Topology.IsInducing.subtypeVal
    have hg_range : range g_sph = S_unit := by
      ext w; constructor
      · rintro ⟨u, rfl⟩; exact mem_sphere_zero_iff_norm.mp u.2
      · intro hw; exact ⟨⟨w.1, mem_sphere_zero_iff_norm.mpr hw⟩, Subtype.ext rfl⟩
    have hg_emb : Topology.IsEmbedding g_sph :=
      ⟨hg_ind, fun u v h ↦ Subtype.ext (congrArg (Subtype.val : ↥A_ann → ℂ) h)⟩
    let e_circ : Circle ≃ₜ S_unit := hg_emb.toHomeomorph.trans (Homeomorph.setCongr hg_range)
    exact TauCeti.isJordanCurve_iff.mpr ⟨e_circ.symm⟩
  let K_WV : Set ℂ := Subtype.val '' (p ⁻¹' S_unit)
  have hKWV_eq : K_WV = Subtype.val '' (Φ '' S_unit) := by rw [hΦ_sph]
  have hKWV_jc : IsJordanCurve K_WV := by
    rw [hKWV_eq]
    have h1 : IsJordanCurve (Φ '' S_unit) := hS_unit_jc.image_homeomorph Φ
    exact h1.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  have hKWV_sub : K_WV ⊆ f ⁻¹' C := by
    rintro _ ⟨z, hz, rfl⟩
    change f z.1 ∈ C
    rw [← he_sph]
    refine ⟨(p z).1, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]; exact hz
    · dsimp [p]; exact e.apply_symm_apply _
  have hz₀_KWV : z₀ ∈ K_WV := by
    refine ⟨⟨z₀, mem_connectedComponentIn hz₀_W⟩, ?_, rfl⟩
    change ‖e.symm (f z₀)‖ = 1
    have hfz₀ : f z₀ ∈ C := hz₀
    rw [← he_sph] at hfz₀
    rcases hfz₀ with ⟨u, hu, hfu⟩
    rw [← hfu, e.symm_apply_apply]
    rwa [Metric.mem_sphere, dist_zero_right] at hu
  have hKcomp_eq : K_comp = K_WV := by
    refine Subset.antisymm ?_ ?_
    · have hsub_Wall : K_comp ⊆ W_all := (connectedComponentIn_subset (f ⁻¹' C) z₀).trans
        (preimage_mono hCV)
      have hsub_WV : K_comp ⊆ W_V :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hz₀) hsub_Wall
      rintro x hx
      refine ⟨⟨x, hsub_WV hx⟩, ?_, rfl⟩
      have hfx : f x ∈ C := connectedComponentIn_subset (f ⁻¹' C) z₀ hx
      rw [← he_sph] at hfx
      rcases hfx with ⟨u, hu, hfu⟩
      change ‖e.symm (f x)‖ = 1
      rw [← hfu, e.symm_apply_apply]
      rwa [Metric.mem_sphere, dist_zero_right] at hu
    · exact hKWV_jc.isConnected.isPreconnected.subset_connectedComponentIn hz₀_KWV hKWV_sub
  have hf_Kcomp : f '' K_comp = C := by
    rw [hKcomp_eq]
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hKWV_sub hx
    · intro hyC
      have hyC' := hyC
      rw [← he_sph] at hyC'
      rcases hyC' with ⟨u, hu, rfl⟩
      have hu_ann : u ∈ A_ann := by
        rw [Metric.mem_sphere, dist_zero_right] at hu
        exact ⟨by linarith, by linarith⟩
      let w : ↥A_ann := ⟨u, hu_ann⟩
      have hp_surj : Function.Surjective p := by
        have hclopen : IsClopen (range p) :=
          ⟨hp_prop.isClosedMap.isClosed_range, hp_cov.isLocalHomeomorph.isOpenMap.isOpen_range⟩
        rw [← range_eq_univ]
        exact hclopen.eq_univ (range_nonempty p)
      obtain ⟨z, hz⟩ := hp_surj w
      have hzS : z ∈ p ⁻¹' S_unit := by
        change ‖(p z).1‖ = 1
        rw [hz]
        rwa [Metric.mem_sphere, dist_zero_right] at hu
      refine ⟨z.1, ⟨z, hzS, rfl⟩, ?_⟩
      have hval : e.symm (f z.1) = u := congrArg Subtype.val hz
      rw [← hval, e.apply_symm_apply]
  have hKcomp_jc : IsJordanCurve K_comp := hKcomp_eq ▸ hKWV_jc
  refine ⟨hKcomp_jc, hf_Kcomp, ?_⟩
  let D_in : Set ℂ := jordanInside K_comp
  have hDin_open : IsOpen D_in := hKcomp_jc.isOpen_jordanInside
  have hDin_conn : IsConnected D_in := hKcomp_jc.isConnected_jordanInside
  have hDin_cl : closure D_in = filledHull K_comp := hKcomp_jc.closure_jordanInside
  have himg_open : IsOpen (f '' D_in) := hf_open D_in hDin_open
  have himg_conn : IsConnected (f '' D_in) := hDin_conn.image f hf_cont.continuousOn
  have himg_cl : closure (f '' D_in) = (f '' D_in) ∪ C := by
    have hcl_eq : closure (f '' D_in) = f '' closure D_in :=
      Subset.antisymm
        ((hf_prop.isClosedMap (closure D_in) isClosed_closure).closure_subset_iff.mpr
          (image_mono subset_closure))
        (image_closure_subset_closure_image hf_cont)
    rw [hcl_eq, hDin_cl, ← TauCeti.jordanInside_union_self K_comp, image_union, hf_Kcomp]
  have himg_bdd : Bornology.IsBounded (f '' D_in) :=
    ((hKcomp_jc.isCompact_filledHull.image hf_cont).isBounded).subset
      (image_mono (TauCeti.jordanInside_subset_filledHull K_comp))
  have hC_int : interior C = ∅ := by
    rw [← he_sph, ← e.image_interior, interior_sphere 0 (by norm_num), image_empty]
  have hdiff_ne : ((f '' D_in) \ C).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hsub_empty := interior_mono hemp
    rw [himg_open.interior_eq, hC_int, subset_empty_iff] at hsub_empty
    exact himg_conn.nonempty.ne_empty hsub_empty
  have himg_disj_out : Disjoint (f '' D_in) (jordanOutside C) := by
    rw [disjoint_left]
    intro y hy_img hy_out
    have hsub_cov : jordanOutside C ⊆ (f '' D_in) ∪ (closure (f '' D_in))ᶜ := by
      intro w hw_out
      by_cases hw_in : w ∈ f '' D_in
      · exact Or.inl hw_in
      · refine Or.inr fun hw_cl ↦ ?_
        rw [himg_cl] at hw_cl
        rcases hw_cl with hw_img | hwC
        · exact hw_in hw_img
        · exact TauCeti.jordanOutside_subset_compl C hw_out hwC
    have hsep := hC.isConnected_jordanOutside.isPreconnected (f '' D_in) (closure (f '' D_in))ᶜ
      himg_open isClosed_closure.isOpen_compl hsub_cov
      ⟨y, hy_out, hy_img⟩
    by_cases hex_compl : (jordanOutside C ∩ (closure (f '' D_in))ᶜ).Nonempty
    · obtain ⟨w, _, hw_img, hw_compl⟩ := hsep hex_compl
      exact hw_compl (subset_closure hw_img)
    · rw [not_nonempty_iff_eq_empty] at hex_compl
      have hout_sub : jordanOutside C ⊆ f '' D_in := by
        intro w hw_out
        rcases hsub_cov hw_out with hw_img | hw_compl
        · exact hw_img
        · exact absurd (show w ∈ (∅ : Set ℂ) from hex_compl ▸ ⟨hw_out, hw_compl⟩) False.elim
      exact hC.not_isBounded_jordanOutside (himg_bdd.subset hout_sub)
  have himg_disj_C : Disjoint (f '' D_in) C := by
    rw [disjoint_left]
    intro y hy_img hyC
    have hy_fr : y ∈ frontier (jordanOutside C) := hC.frontier_jordanOutside.symm ▸ hyC
    obtain ⟨w, hw_img, hw_out⟩ := _root_.mem_closure_iff.mp hy_fr.1 (f '' D_in) himg_open hy_img
    exact disjoint_left.mp himg_disj_out hw_img hw_out
  have himg_sub_in : f '' D_in ⊆ jordanInside C := by
    intro y hy
    have hy_c : y ∈ jordanInside C ∪ jordanOutside C := by
      rw [TauCeti.jordanInside_union_jordanOutside]
      exact disjoint_left.mp himg_disj_C hy
    exact hy_c.resolve_right fun hy_out ↦ disjoint_left.mp himg_disj_out hy hy_out
  obtain ⟨y₀, hy₀_img, _⟩ := hdiff_ne
  have hy₀_in : y₀ ∈ jordanInside C := himg_sub_in hy₀_img
  refine Subset.antisymm himg_sub_in fun w hw_in ↦ ?_
  have hsub_cov : jordanInside C ⊆ (f '' D_in) ∪ (closure (f '' D_in))ᶜ := by
    intro x hx_in
    by_cases hx_img : x ∈ f '' D_in
    · exact Or.inl hx_img
    · refine Or.inr fun hx_cl ↦ ?_
      rw [himg_cl] at hx_cl
      rcases hx_cl with hx_img' | hxC
      · exact hx_img hx_img'
      · exact (TauCeti.disjoint_jordanInside_self C).notMem_of_mem_left hx_in hxC
  by_cases hex_compl : (jordanInside C ∩ (closure (f '' D_in))ᶜ).Nonempty
  · obtain ⟨x, _, hx_img, hx_compl⟩ :=
      hC.isConnected_jordanInside.isPreconnected (f '' D_in) (closure (f '' D_in))ᶜ
        himg_open isClosed_closure.isOpen_compl hsub_cov ⟨y₀, hy₀_in, hy₀_img⟩ hex_compl
    exact absurd (subset_closure hx_img) hx_compl
  · rw [not_nonempty_iff_eq_empty] at hex_compl
    rcases hsub_cov hw_in with hw_img | hw_compl
    · exact hw_img
    · exact absurd (show w ∈ (∅ : Set ℂ) from hex_compl ▸ ⟨hw_in, hw_compl⟩) False.elim

end Papers.arxiv_2408_11256
