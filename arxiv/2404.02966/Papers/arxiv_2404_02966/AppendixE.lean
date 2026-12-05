module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.LiebRobinson
public import Papers.arxiv_2404_02966.ConcentratedComm
public import Papers.arxiv_2404_02966.MagnusPerm
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Lieb–Robinson Evolution of Local and Concentrated Hamiltonians (Appendix E, Part 1)

This module proves the Heisenberg-evolution concentration results in Appendix E of
`arXiv:2404.02966` (`lem:decomposing-using-LR`, `lem:evolved-concentrated-1-local`, and `cor:BI`),
together with adjoint and simplex-integral closure helpers for `IsConcentratedHam`.

## Main results

* `Papers.arxiv_2404_02966.IsConcentratedString.conjTranspose`,
  `IsConcentratedHam.conjTranspose`: closure of concentrated strings and Hamiltonians under
  adjoint (`conjTranspose`).
* `supportedOn_simplexInt`, `norm_simplexInt_le`, `isConcentratedHam_simplexInt`: support,
  norm, and concentrated-Hamiltonian closure under `q`-dimensional simplex integration.
* `norm_heisenbergEvol_sub_localProjector_le`: Lieb–Robinson error bound for truncating
  `e^{i A t} O e^{-i A t}` to a ball `ball n i (r₀ + s)` via `localProjector`.
* `isConcentrated_heisenbergEvol_single`: Appendix E, Lemma `lem:decomposing-using-LR`.
* `isConcentratedHam_heisenbergEvol_one_local`: Appendix E, Lemma
  `lem:evolved-concentrated-1-local` with verbatim constant `c' = 16 K c χ^2 e^{v |t| - 1/χ}`.
* `isConcentratedHam_heisenbergEvol_k_local`, `isConcentratedHam_interactionHam`: Appendix E,
  Corollary `cor:BI` for `k`-local Hamiltonians and the interaction-picture generator `B_I(t)`.
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section AdjointAndSimplexClosure

/-- Closure of `IsConcentratedString` under `conjTranspose` (reversing factor order). -/
lemma IsConcentratedString.conjTranspose {n k : ℕ} {c κ : ℝ} {S : Finset ℕ} {O : QubitOp n}
    (hO : IsConcentratedString n k c κ S O) :
    IsConcentratedString n k c κ S (Oᴴ) := by
  rcases isConcentratedString_iff.mp hO with ⟨centers, factors, hlat, hS, rfl, hfac⟩
  refine isConcentratedString_iff.mpr
    ⟨fun j => centers j.rev, fun j => (factors j.rev)ᴴ, fun j => hlat j.rev, ?_, ?_,
      fun j => (hfac j.rev).conjTranspose⟩
  · rw [hS]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨j.rev, by simpa using hj⟩, fun ⟨j, hj⟩ => ⟨j.rev, hj⟩⟩
  · have hrev : ∀ {m : ℕ} (fs : Fin m → QubitOp n),
        ((List.ofFn fs).prod)ᴴ = (List.ofFn fun j : Fin m => (fs j.rev)ᴴ).prod := by
      intro m
      induction m with
      | zero => intro fs; simp
      | succ m ih =>
        intro fs
        rw [List.ofFn_succ, List.prod_cons, Matrix.conjTranspose_mul,
          List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
          Fin.rev_last, ih (fun j => fs j.succ)]
        congr 1
        refine congrArg List.prod (List.ext_getElem (by simp) fun i h1 h2 => ?_)
        simp only [List.getElem_ofFn]
        have hi_lt : i < m := by simpa using h1
        have hidx : (⟨i, hi_lt⟩ : Fin m).rev.succ = (⟨i, hi_lt⟩ : Fin m).castSucc.rev := by
          ext; simp [Fin.rev]; omega
        rw [hidx]
    exact hrev factors

/-- Closure of `IsConcentratedHam` under `conjTranspose`. -/
lemma IsConcentratedHam.conjTranspose {n k : ℕ} {c κ d : ℝ} {H : QubitOp n}
    (hH : IsConcentratedHam n c κ k d H) :
    IsConcentratedHam n c κ k d (Hᴴ) := by
  rcases isConcentratedHam_iff.mp hH with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  refine isConcentratedHam_iff.mpr ⟨m, a, S, fun μ => (Hterm μ)ᴴ, ?_,
    fun μ => (hstr μ).conjTranspose, hdeg⟩
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hreal : (a μ • Hterm μ)ᴴ = a μ • (Hterm μ)ᴴ := by
    change star (a μ • Hterm μ) = a μ • star (Hterm μ)
    rw [star_smul, star_trivial]
  exact hreal

/-- Parametric continuity of `simplexInt` along a parameter space `α`. -/
private lemma continuous_simplexInt_param' {n : ℕ} :
    ∀ (q : ℕ) {α : Type*} [TopologicalSpace α] {F : α → (Fin q → ℝ) → QubitOp n},
      Continuous (Function.uncurry F) →
      Continuous (fun p : α × ℝ => simplexInt q (F p.1) p.2) := by
  intro q
  induction q with
  | zero =>
    intro α _ F hF
    have hfun : (fun p : α × ℝ => simplexInt 0 (F p.1) p.2) =
        fun p => Function.uncurry F (p.1, Fin.elim0) := funext fun _ => simplexInt_zero _ _
    rw [hfun]
    exact hF.comp (continuous_fst.prodMk continuous_const)
  | succ q ih =>
    intro α _ F hF
    let G : (α × ℝ) → (Fin q → ℝ) → QubitOp n := fun p xs =>
      F p.1 (Fin.cons (α := fun _ => ℝ) p.2 xs)
    have hG_cont : Continuous (Function.uncurry G) := by
      have hfun : Function.uncurry G =
          fun z : (α × ℝ) × (Fin q → ℝ) =>
            Function.uncurry F (z.1.1, Fin.cons (α := fun _ => ℝ) z.1.2 z.2) := rfl
      rw [hfun]
      exact hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fin_cons q).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    have hinner : Continuous (fun p : α × ℝ => simplexInt q (G p) p.2) :=
      (ih (α := α × ℝ) hG_cont).comp (continuous_id.prodMk continuous_snd)
    have hgoal : (fun p : α × ℝ => simplexInt (q + 1) (F p.1) p.2) =
        fun p : α × ℝ => ∫ τ in (0 : ℝ)..p.2, simplexInt q (G (p.1, τ)) τ :=
      funext fun p => simplexInt_succ q (F p.1) p.2
    rw [hgoal]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := (0 : ℝ))
      (f := fun (p : α × ℝ) (τ : ℝ) => simplexInt q (G (p.1, τ)) τ)
      (s := fun p : α × ℝ => p.2)
      (by
        have hfun : Function.uncurry (fun (p : α × ℝ) (τ : ℝ) => simplexInt q (G (p.1, τ)) τ) =
            fun z : (α × ℝ) × ℝ => simplexInt q (G (z.1.1, z.2)) z.2 := rfl
        rw [hfun]
        exact hinner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      continuous_snd

/-- Continuity of the inner integrand `τ ↦ simplexInt q (fun xs => F (Fin.cons τ xs)) τ`. -/
lemma continuous_simplexInt_inner {n : ℕ} {q : ℕ} {F : (Fin (q + 1) → ℝ) → QubitOp n}
    (hF : Continuous F) :
    Continuous (fun τ : ℝ => simplexInt q (fun xs => F (Fin.cons (α := fun _ => ℝ) τ xs)) τ) := by
  have hG : Continuous (Function.uncurry (fun (τ : ℝ) (xs : Fin q → ℝ) =>
      F (Fin.cons (α := fun _ => ℝ) τ xs))) := hF.comp (continuous_fin_cons q)
  exact (continuous_simplexInt_param' q hG).comp (continuous_id.prodMk continuous_id)

/-- Support preservation under `q`-dimensional simplex integration. -/
lemma supportedOn_simplexInt {n : ℕ} :
    ∀ (q : ℕ) {S : Finset ℕ} {F : (Fin q → ℝ) → QubitOp n} (t : ℝ),
      Continuous F → (∀ xs, SupportedOn n S (F xs)) →
      SupportedOn n S (simplexInt q F t) := by
  intro q
  induction q with
  | zero =>
    intro S F t _ hsupp
    rw [simplexInt_zero]
    exact hsupp Fin.elim0
  | succ q ih =>
    intro S F t hF hsupp
    have hS : S ⊆ Lattice n := (supportedOn_iff.mp (hsupp (fun _ => 0))).1
    rw [simplexInt_succ]
    refine supportedOn_intervalIntegral hS (continuous_simplexInt_inner hF).continuousOn
      fun τ _ => ?_
    exact ih τ (hF.comp ((continuous_fin_cons q).comp (continuous_const.prodMk continuous_id)))
      fun xs => hsupp (Fin.cons τ xs)

/-- Operator-norm bound for `q`-dimensional simplex integration:
if `‖F xs‖ ≤ M` for all `xs ∈ [0, t]^q` (`t ≥ 0`), then `‖simplexInt q F t‖ ≤ M * t^q / q!`. -/
lemma norm_simplexInt_le {n : ℕ} :
    ∀ (q : ℕ) {F : (Fin q → ℝ) → QubitOp n} {M t : ℝ},
      Continuous F → 0 ≤ M → 0 ≤ t →
      (∀ xs : Fin q → ℝ, (∀ i, xs i ∈ Set.Icc (0 : ℝ) t) → ‖F xs‖ ≤ M) →
      ‖simplexInt q F t‖ ≤ M * t ^ q / (q.factorial : ℝ) := by
  intro q
  induction q with
  | zero =>
    intro F M t _ _ _ hbound
    rw [simplexInt_zero]
    simpa using hbound Fin.elim0 fun i => i.elim0
  | succ q ih =>
    intro F M t hF hM ht hbound
    rw [simplexInt_succ]
    have hcont := continuous_simplexInt_inner hF
    have hpoint : ∀ τ ∈ Set.Icc (0 : ℝ) t,
        ‖simplexInt q (fun xs => F (Fin.cons (α := fun _ => ℝ) τ xs)) τ‖ ≤
          M * τ ^ q / (q.factorial : ℝ) := by
      intro τ hτ
      refine ih (hF.comp ((continuous_fin_cons q).comp (continuous_const.prodMk continuous_id)))
        hM hτ.1 fun xs hxs => hbound (Fin.cons τ xs) fun j => ?_
      refine Fin.cases hτ (fun i => ⟨(hxs i).1, (hxs i).2.trans hτ.2⟩) j
    calc ‖∫ τ in (0 : ℝ)..t, simplexInt q (fun xs => F (Fin.cons (α := fun _ => ℝ) τ xs)) τ‖
        ≤ ∫ τ in (0 : ℝ)..t,
            ‖simplexInt q (fun xs => F (Fin.cons (α := fun _ => ℝ) τ xs)) τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ τ in (0 : ℝ)..t, M * τ ^ q / (q.factorial : ℝ) := by
          refine intervalIntegral.integral_mono_on ht (hcont.norm.intervalIntegrable 0 t)
            (((continuous_const.mul (continuous_pow q)).div_const _).intervalIntegrable 0 t)
            hpoint
      _ = M * t ^ (q + 1) / ((q + 1).factorial : ℝ) := by
          simp_rw [mul_div_assoc]
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow,
            zero_pow (Nat.succ_ne_zero q), sub_zero, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_succ]
          have hqfac : ((q.factorial : ℕ) : ℝ) ≠ 0 := by positivity
          have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hqfac, hq1]

/-- Closure of `IsConcentratedHam` under `q`-dimensional simplex integration. -/
lemma isConcentratedHam_simplexInt {n : ℕ} :
    ∀ (q : ℕ) {k : ℕ} {c κ d t : ℝ} {F : (Fin q → ℝ) → QubitOp n},
      Continuous F → 0 ≤ c → 0 < κ → 1 ≤ k → 0 ≤ d → 0 ≤ t →
      (∀ xs : Fin q → ℝ, (∀ i, xs i ∈ Set.Icc (0 : ℝ) t) →
        IsConcentratedHam n c κ k d (F xs)) →
      IsConcentratedHam n c κ k (t ^ q * d) (simplexInt q F t) := by
  intro q
  induction q with
  | zero =>
    intro k c κ d t F _ _ _ _ _ _ hmem
    rw [simplexInt_zero]
    simpa using hmem Fin.elim0 fun i => i.elim0
  | succ q ih =>
    intro k c κ d t F hF hc hκ hk hd ht hmem
    rw [simplexInt_succ]
    have hcont := continuous_simplexInt_inner hF
    have hinner : ∀ τ ∈ Set.Icc (0 : ℝ) t,
        IsConcentratedHam n c κ k (t ^ q * d)
          (simplexInt q (fun xs => F (Fin.cons (α := fun _ => ℝ) τ xs)) τ) := by
      intro τ hτ
      have hτ_mem := ih
        (hF.comp ((continuous_fin_cons q).comp (continuous_const.prodMk continuous_id)))
        hc hκ hk hd hτ.1 fun xs hxs => hmem (Fin.cons τ xs) fun j =>
          Fin.cases hτ (fun i => ⟨(hxs i).1, (hxs i).2.trans hτ.2⟩) j
      exact hτ_mem.mono hc le_rfl hκ le_rfl
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.1 hτ.2 q) hd)
    have hres := isConcentratedHam_intervalIntegral hc hκ hk ht hcont.continuousOn hinner
    simpa [pow_succ', mul_assoc] using hres

end AdjointAndSimplexClosure

section LiebRobinsonConcentration

/-- Continuity of `localProjector n i r` on `QubitOp n`. -/
lemma continuous_localProjector (n i r : ℕ) : Continuous (localProjector n i r) := by
  have hEq : localProjector n i r = fun O =>
      ((4 : ℂ) ^ (Lattice n \ ball n i r).card)⁻¹ •
        ∑ P : ↥(Lattice n \ ball n i r) → Fin 4,
          pauliOp Finset.sdiff_subset P * O * pauliOp Finset.sdiff_subset P :=
    funext (localProjector_eq_pauli_average n i r)
  rw [hEq]
  refine (continuous_const (y := ((4 : ℂ) ^ (Lattice n \ ball n i r).card)⁻¹)).smul
    (continuous_finset_sum_poly _ fun P _ => ?_)
  exact (continuous_const.mul continuous_id).mul continuous_const

/-- When `i ∈ Lattice n` and `n ≤ r`, `ball n i r = Lattice n`, so `localProjector n i r O = O`. -/
lemma localProjector_eq_self_of_ge_n {n i r : ℕ} (hi : i ∈ Lattice n) (hr : n ≤ r)
    (O : QubitOp n) : localProjector n i r O = O :=
  localProjector_eq_self_of_le hi hr O

/-- Telescoping shell `P_{i, r}(O) - P_{i, r-1}(O)` (with `P_{i, -1} = 0`). -/
def projectorShell (n i : ℕ) (O : QubitOp n) (r : ℕ) : QubitOp n :=
  if r = 0 then localProjector n i 0 O
  else localProjector n i r O - localProjector n i (r - 1) O

lemma projectorShell_eq (n i : ℕ) (O : QubitOp n) (r : ℕ) :
    projectorShell n i O r =
      if r = 0 then localProjector n i 0 O
      else localProjector n i r O - localProjector n i (r - 1) O := by rfl

lemma supportedOn_projectorShell {n i : ℕ} (O : QubitOp n) (r : ℕ) :
    SupportedOn n (ball n i r) (projectorShell n i O r) := by
  unfold projectorShell
  split_ifs with hr
  · subst hr; exact supportedOn_localProjector n i 0 O
  · refine (supportedOn_localProjector n i r O).sub ?_
    exact (supportedOn_localProjector n i (r - 1) O).mono
      (ball_mono (Nat.sub_le r 1)) (ball_subset_lattice n i r)

lemma continuous_projectorShell {n i r : ℕ} {F : ℝ → QubitOp n} (hF : Continuous F) :
    Continuous (fun t : ℝ => projectorShell n i (F t) r) := by
  unfold projectorShell
  split_ifs
  · exact (continuous_localProjector n i 0).comp hF
  · exact ((continuous_localProjector n i r).comp hF).sub
      ((continuous_localProjector n i (r - 1)).comp hF)

lemma hasSum_projectorShell {n i : ℕ} (hi : i ∈ Lattice n) (O : QubitOp n) :
    HasSum (projectorShell n i O) O := by
  have hzero : ∀ r : ℕ, r ∉ Finset.range (n + 1) → projectorShell n i O r = 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hr_pos : r ≠ 0 := by omega
    unfold projectorShell
    simp only [hr_pos, ↓reduceIte]
    rw [localProjector_eq_self_of_ge_n hi (by omega),
      localProjector_eq_self_of_ge_n hi (by omega), sub_self]
  have hsum : ∑ r ∈ Finset.range (n + 1), projectorShell n i O r = O := by
    have htele : ∀ m : ℕ, ∑ r ∈ Finset.range (m + 1), projectorShell n i O r =
        localProjector n i m O := by
      intro m
      induction m with
      | zero => simp [projectorShell]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp [projectorShell]
    rw [htele n]
    exact localProjector_eq_self_of_ge_n hi le_rfl O
  simpa only [hsum] using
    hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hzero

/-- Lieb–Robinson local-projector approximation bound: if `O` is supported on `ball n i r₀`
and `A` is geometrically local of range `χ ≥ 1`, then for every `s : ℕ` and `t : ℝ`,
`‖e^{iAt} O e^{-iAt} - P_{i, r₀ + s}(e^{iAt} O e^{-iAt})‖` is at most
`2 (2 r₀ + 1) ‖O‖ e^{v |t|} e^{-(s + 1)/χ}`. -/
lemma norm_heisenbergEvol_sub_localProjector_le {n χ i r₀ s : ℕ} {A O : QubitOp n}
    (hχ : 1 ≤ χ) (hA : IsGeometricallyLocal n χ A)
    (hO : SupportedOn n (ball n i r₀) O) (t : ℝ) :
    ‖heisenbergEvol A t O - localProjector n i (r₀ + s) (heisenbergEvol A t O)‖ ≤
      2 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) *
        Real.exp (-((s + 1 : ℕ) : ℝ) / (χ : ℝ)) := by
  refine norm_sub_localProjector_le fun U hU hUsupp => ?_
  have hdisj : Disjoint (Lattice n \ ball n i (r₀ + s)) (ball n i r₀) := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    have hx_not : x ∉ ball n i (r₀ + s) := (Finset.mem_sdiff.mp hx).2
    exact hx_not (ball_mono (Nat.le_add_right r₀ s) hx0)
  have hR : ∀ x ∈ Lattice n \ ball n i (r₀ + s), ∀ y ∈ ball n i r₀, s + 1 ≤ Nat.dist x y := by
    intro x hx y hy
    rw [Finset.mem_sdiff] at hx
    have hxlt : x < n := Finset.mem_range.mp hx.1
    have hgt : r₀ + s < Nat.dist i x := by
      by_contra hle; push Not at hle
      exact hx.2 (mem_ball.mpr ⟨hxlt, hle⟩)
    have hyle : Nat.dist i y ≤ r₀ := (mem_ball.mp hy).2
    have htri := Nat.dist.triangle_inequality i y x
    rw [Nat.dist_comm y x] at htri
    omega
  rw [lie_skew_op, norm_neg]
  have hlr := lieb_robinson_bound hχ hA hUsupp hO hdisj hR t
  have hU_norm : ‖U‖ = 1 := norm_of_mem_unitary hU
  have hcard : (min ((Lattice n \ ball n i (r₀ + s)).card : ℝ) ((ball n i r₀).card : ℝ)) ≤
      2 * (r₀ : ℝ) + 1 := by
    have h2 : ((ball n i r₀).card : ℝ) ≤ 2 * (r₀ : ℝ) + 1 := by
      exact_mod_cast card_ball_le n i r₀
    exact (min_le_right _ _).trans h2
  have hexp_sub : Real.exp (liebRobinsonVel χ * |t|) - 1 ≤ Real.exp (liebRobinsonVel χ * |t|) := by
    linarith
  have hexp_nn : 0 ≤ Real.exp (liebRobinsonVel χ * |t|) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (liebRobinsonVel_pos χ).le (abs_nonneg t)))
  rw [hU_norm, mul_one] at hlr
  calc ‖⁅heisenbergEvol A t O, U⁆‖
      ≤ 2 * (min (Lattice n \ ball n i (r₀ + s)).card (ball n i r₀).card : ℝ) * ‖O‖ *
          (Real.exp (liebRobinsonVel χ * |t|) - 1) *
          Real.exp (-((s + 1 : ℕ) : ℝ) / (χ : ℝ)) := hlr
    _ ≤ 2 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) *
          Real.exp (-((s + 1 : ℕ) : ℝ) / (χ : ℝ)) := by
        have hstep1 :
            2 * (min (Lattice n \ ball n i (r₀ + s)).card (ball n i r₀).card : ℝ) * ‖O‖ ≤
            2 * (2 * (r₀ : ℝ) + 1) * ‖O‖ := by
          gcongr
        have hstep2 := mul_le_mul hstep1 hexp_sub hexp_nn (by positivity)
        exact mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le

/-- Norm bound for the telescoping shell
`V_{i, r₀, s}(t) = (P_{i, r₀ + s} - P_{i, r₀ + s - 1}) O(t)` for `s ≥ 1` and `P_{i, r₀} O(t)` for
`s = 0`. -/
lemma norm_shifted_shell_le {n χ i r₀ s : ℕ} {A O : QubitOp n}
    (hχ : 1 ≤ χ) (hA : IsGeometricallyLocal n χ A)
    (hO : SupportedOn n (ball n i r₀) O) (t : ℝ) :
    ‖if s = 0 then localProjector n i r₀ (heisenbergEvol A t O)
      else localProjector n i (r₀ + s) (heisenbergEvol A t O) -
        localProjector n i (r₀ + s - 1) (heisenbergEvol A t O)‖ ≤
      4 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) *
        Real.exp (-(s : ℝ) / (χ : ℝ)) := by
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (liebRobinsonVel χ * |t|) :=
    Real.one_le_exp (mul_nonneg (liebRobinsonVel_pos χ).le (abs_nonneg t))
  by_cases hs : s = 0
  · subst hs
    simp only [↓reduceIte, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    calc ‖localProjector n i r₀ (heisenbergEvol A t O)‖
        ≤ ‖heisenbergEvol A t O‖ := norm_localProjector_le n i r₀ _
      _ = ‖O‖ := norm_heisenbergEvol hA.isHermitian t O
      _ ≤ 4 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) := by
          have h1 : (1 : ℝ) ≤ 4 * (2 * (r₀ : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) r₀]
          have h2 : (1 : ℝ) ≤ 4 * (2 * (r₀ : ℝ) + 1) * Real.exp (liebRobinsonVel χ * |t|) := by
            nlinarith
          nlinarith [norm_nonneg O]
  · simp only [hs, ↓reduceIte]
    have hsplit : localProjector n i (r₀ + s) (heisenbergEvol A t O) -
          localProjector n i (r₀ + s - 1) (heisenbergEvol A t O) =
        (heisenbergEvol A t O - localProjector n i (r₀ + s - 1) (heisenbergEvol A t O)) -
          (heisenbergEvol A t O - localProjector n i (r₀ + s) (heisenbergEvol A t O)) := by abel
    rw [hsplit]
    have hsub_eq : r₀ + s - 1 = r₀ + (s - 1) := by omega
    rw [hsub_eq]
    have h1 := norm_heisenbergEvol_sub_localProjector_le (s := s - 1) hχ hA hO t
    have h2 := norm_heisenbergEvol_sub_localProjector_le (s := s) hχ hA hO t
    have hsm1 : ((s - 1 + 1 : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast (by omega : s - 1 + 1 = s)
    rw [hsm1] at h1
    have hexp_le : Real.exp (-((s + 1 : ℕ) : ℝ) / (χ : ℝ)) ≤ Real.exp (-(s : ℝ) / (χ : ℝ)) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hχ_pos.le
      push_cast; linarith
    calc ‖(heisenbergEvol A t O - localProjector n i (r₀ + (s - 1)) (heisenbergEvol A t O)) -
            (heisenbergEvol A t O - localProjector n i (r₀ + s) (heisenbergEvol A t O))‖
        ≤ ‖heisenbergEvol A t O - localProjector n i (r₀ + (s - 1)) (heisenbergEvol A t O)‖ +
            ‖heisenbergEvol A t O - localProjector n i (r₀ + s) (heisenbergEvol A t O)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) *
            Real.exp (-(s : ℝ) / (χ : ℝ)) +
          2 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) *
            Real.exp (-((s + 1 : ℕ) : ℝ) / (χ : ℝ)) := add_le_add h1 h2
      _ ≤ 2 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) *
            Real.exp (-(s : ℝ) / (χ : ℝ)) +
          2 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) *
            Real.exp (-(s : ℝ) / (χ : ℝ)) := by
          gcongr
      _ = 4 * (2 * (r₀ : ℝ) + 1) * ‖O‖ * Real.exp (liebRobinsonVel χ * |t|) *
            Real.exp (-(s : ℝ) / (χ : ℝ)) := by ring

/-- Sharper form of Lemma `lem:decomposing-using-LR` for any single-site operator `B` with
`‖B‖ ≤ 1`: `e^{iAt} B e^{-iAt} ∈ C_i(4 e^{v |t|}, χ)`. -/
lemma isConcentrated_heisenbergEvol_single_sharp {n χ i : ℕ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hi : i ∈ Lattice n) (hA : IsGeometricallyLocal n χ A)
    (hB : SupportedOn n {i} B) (hnorm : ‖B‖ ≤ 1) (t : ℝ) :
    IsConcentrated n i (4 * Real.exp (liebRobinsonVel χ * |t|)) (χ : ℝ)
      (heisenbergEvol A t B) := by
  have hball0 : ({i} : Finset ℕ) = ball n i 0 := by
    ext x
    simp only [Finset.mem_singleton, mem_ball, Nat.le_zero]
    exact ⟨fun h => ⟨h ▸ Finset.mem_range.mp hi, by rw [h, Nat.dist_self]⟩,
      fun h => by unfold Nat.dist at h; omega⟩
  rw [hball0] at hB
  refine isConcentrated_iff.mpr ⟨projectorShell n i (heisenbergEvol A t B),
    hasSum_projectorShell hi (heisenbergEvol A t B), fun r => ⟨supportedOn_projectorShell _ r, ?_⟩⟩
  have hsh := norm_shifted_shell_le (r₀ := 0) (s := r) hχ hA hB t
  have hEq : projectorShell n i (heisenbergEvol A t B) r =
      if r = 0 then localProjector n i 0 (heisenbergEvol A t B)
      else localProjector n i (0 + r) (heisenbergEvol A t B) -
        localProjector n i (0 + r - 1) (heisenbergEvol A t B) := by
    unfold projectorShell; simp
  rw [hEq]
  calc ‖if r = 0 then localProjector n i 0 (heisenbergEvol A t B)
          else localProjector n i (0 + r) (heisenbergEvol A t B) -
            localProjector n i (0 + r - 1) (heisenbergEvol A t B)‖
      ≤ 4 * (2 * ((0 : ℕ) : ℝ) + 1) * ‖B‖ * Real.exp (liebRobinsonVel χ * |t|) *
          Real.exp (-(r : ℝ) / (χ : ℝ)) := hsh
    _ ≤ 4 * Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-(r : ℝ) / (χ : ℝ)) := by
        simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
        have hnn : 0 ≤ 4 * Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-(r : ℝ) / (χ : ℝ)) := by
          positivity
        nlinarith [Real.exp_pos (liebRobinsonVel χ * |t|), Real.exp_pos (-(r : ℝ) / (χ : ℝ))]

/-- Lemma `lem:decomposing-using-LR` (Appendix E, lines 985–1025): if `B` is a unit-norm
operator supported on a single site `i ∈ Lattice n` and `A` is geometrically local with
interaction range `χ ≥ 1`, then `e^{iAt} B e^{-iAt} ∈ C_i(2 K e^{v |t| - 1/χ}, χ)` with
universal constant `K = 2 e`. -/
theorem isConcentrated_heisenbergEvol_single {n χ i : ℕ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hi : i ∈ Lattice n) (hA : IsGeometricallyLocal n χ A)
    (hB : SupportedOn n {i} B) (hnorm : ‖B‖ ≤ 1) (t : ℝ) :
    IsConcentrated n i
      (2 * (2 * Real.exp 1) * Real.exp (liebRobinsonVel χ * |t| - 1 / (χ : ℝ))) (χ : ℝ)
      (heisenbergEvol A t B) := by
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hχ_ge1 : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hle : 4 * Real.exp (liebRobinsonVel χ * |t|) ≤
      2 * (2 * Real.exp 1) * Real.exp (liebRobinsonVel χ * |t| - 1 / (χ : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-1 / (χ : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hdiv : 1 / (χ : ℝ) ≤ 1 := div_le_one_of_le₀ hχ_ge1 hχ_pos.le
      rw [neg_div]; linarith
    have hsplit : Real.exp (liebRobinsonVel χ * |t| - 1 / (χ : ℝ)) =
        Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-1 / (χ : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    nlinarith [Real.exp_pos (liebRobinsonVel χ * |t|)]
  exact (isConcentrated_heisenbergEvol_single_sharp hχ hi hA hB hnorm t).mono
    (by positivity) hle hχ_pos le_rfl

/-- Elementary quadratic-vs-exponential inequality used in `lem:evolved-concentrated-1-local`
(Appendix E, main.tex:L1069): for all `m : ℕ` and `χ ≥ 1`,
`∑_{r=0}^m (2r + 1) = (m + 1)^2 ≤ 8 χ^2 exp (m / (2 χ))`. -/
private lemma sum_odd_le_eight_sq_exp {χ : ℕ} (hχ : 1 ≤ χ) (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (2 * (r : ℝ) + 1)) ≤
      8 * (χ : ℝ) ^ 2 * Real.exp ((m : ℝ) / (2 * (χ : ℝ))) := by
  have hsum_odd : ∑ r ∈ Finset.range (m + 1), (2 * (r : ℝ) + 1) = ((m : ℝ) + 1) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  rw [hsum_odd]
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hχ_ge1 : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  set x : ℝ := (m : ℝ) / (2 * (χ : ℝ))
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hmx : (m : ℝ) = 2 * (χ : ℝ) * x := by
    dsimp only [x]; field_simp [hχ_pos.ne']
  have htaylor : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at h
    linarith
  have hsq : (x + 1) ^ 2 ≤ 2 * Real.exp x := by nlinarith
  have hm1 : (m : ℝ) + 1 ≤ 2 * (χ : ℝ) * (x + 1) := by nlinarith
  calc ((m : ℝ) + 1) ^ 2
      ≤ (2 * (χ : ℝ) * (x + 1)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    _ = 4 * (χ : ℝ) ^ 2 * (x + 1) ^ 2 := by ring
    _ ≤ 4 * (χ : ℝ) ^ 2 * (2 * Real.exp x) := by gcongr
    _ = 8 * (χ : ℝ) ^ 2 * Real.exp x := by ring

/-- Single-site Heisenberg evolution of a concentrated operator `O ∈ C_i(c, κ)` with `κ ≤ χ`
lies in `C_i(32 c χ^2 e^{v |t|}, 2 χ)`. -/
private lemma isConcentrated_heisenbergEvol_of_isConcentrated {n χ i : ℕ} {c κ : ℝ}
    {A O : QubitOp n} (hχ : 1 ≤ χ) (hi : i ∈ Lattice n) (hc : 0 ≤ c) (hκ : 0 < κ)
    (hκχ : κ ≤ (χ : ℝ)) (hA : IsGeometricallyLocal n χ A)
    (hO : IsConcentrated n i c κ O) (t : ℝ) :
    IsConcentrated n i (32 * c * (χ : ℝ) ^ 2 * Real.exp (liebRobinsonVel χ * |t|))
      (2 * (χ : ℝ)) (heisenbergEvol A t O) := by
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  rcases isConcentrated_iff.mp hO with ⟨g, hsum_g, hg⟩
  let V : ℕ → ℕ → QubitOp n := fun r s =>
    if s = 0 then localProjector n i r (heisenbergEvol A t (g r))
    else localProjector n i (r + s) (heisenbergEvol A t (g r)) -
      localProjector n i (r + s - 1) (heisenbergEvol A t (g r))
  have hV_supp : ∀ r s : ℕ, SupportedOn n (ball n i (r + s)) (V r s) := by
    intro r s
    dsimp only [V]
    split_ifs with hs
    · subst hs; simpa using supportedOn_localProjector n i r (heisenbergEvol A t (g r))
    · refine (supportedOn_localProjector n i (r + s) _).sub ?_
      exact (supportedOn_localProjector n i (r + s - 1) _).mono
        (ball_mono (Nat.sub_le _ 1)) (ball_subset_lattice n i (r + s))
  have hV_norm : ∀ r s : ℕ, ‖V r s‖ ≤
      4 * c * Real.exp (liebRobinsonVel χ * |t|) * (2 * (r : ℝ) + 1) *
        Real.exp (-((r + s : ℕ) : ℝ) / (χ : ℝ)) := by
    intro r s
    have hsh := norm_shifted_shell_le (r₀ := r) (s := s) hχ hA (hg r).1 t
    have hg_le : ‖g r‖ ≤ c * Real.exp (-(r : ℝ) / (χ : ℝ)) := by
      refine (hg r).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) hκ hκχ
    calc ‖V r s‖
        ≤ 4 * (2 * (r : ℝ) + 1) * ‖g r‖ * Real.exp (liebRobinsonVel χ * |t|) *
            Real.exp (-(s : ℝ) / (χ : ℝ)) := hsh
      _ ≤ 4 * (2 * (r : ℝ) + 1) * (c * Real.exp (-(r : ℝ) / (χ : ℝ))) *
            Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-(s : ℝ) / (χ : ℝ)) := by
          have hnn : 0 ≤ 4 * (2 * (r : ℝ) + 1) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hg_le hnn
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = 4 * c * Real.exp (liebRobinsonVel χ * |t|) * (2 * (r : ℝ) + 1) *
            (Real.exp (-(r : ℝ) / (χ : ℝ)) * Real.exp (-(s : ℝ) / (χ : ℝ))) := by ring
      _ = 4 * c * Real.exp (liebRobinsonVel χ * |t|) * (2 * (r : ℝ) + 1) *
            Real.exp (-((r + s : ℕ) : ℝ) / (χ : ℝ)) := by
          rw [← Real.exp_add]; congr 2; push_cast; ring
  let B' : ℕ → QubitOp n := fun m => ∑ r ∈ Finset.range (m + 1), V r (m - r)
  have hB'_supp : ∀ m : ℕ, SupportedOn n (ball n i m) (B' m) := fun m => by
    refine supportedOn_sum (ball_subset_lattice n i m) fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hrm : r + (m - r) = m := by omega
    simpa only [hrm] using hV_supp r (m - r)
  have hB'_norm : ∀ m : ℕ, ‖B' m‖ ≤
      32 * c * (χ : ℝ) ^ 2 * Real.exp (liebRobinsonVel χ * |t|) *
        Real.exp (-(m : ℝ) / (2 * (χ : ℝ))) := by
    intro m
    calc ‖B' m‖
        ≤ ∑ r ∈ Finset.range (m + 1), ‖V r (m - r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (m + 1),
            4 * c * Real.exp (liebRobinsonVel χ * |t|) * (2 * (r : ℝ) + 1) *
              Real.exp (-(m : ℝ) / (χ : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hrm : r + (m - r) = m := by omega
          simpa only [hrm] using hV_norm r (m - r)
      _ = 4 * c * Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-(m : ℝ) / (χ : ℝ)) *
            ∑ r ∈ Finset.range (m + 1), (2 * (r : ℝ) + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 4 * c * Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-(m : ℝ) / (χ : ℝ)) *
            (8 * (χ : ℝ) ^ 2 * Real.exp ((m : ℝ) / (2 * (χ : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_odd_le_eight_sq_exp hχ m) (by positivity)
      _ = 32 * c * (χ : ℝ) ^ 2 * Real.exp (liebRobinsonVel χ * |t|) *
            (Real.exp (-(m : ℝ) / (χ : ℝ)) * Real.exp ((m : ℝ) / (2 * (χ : ℝ)))) := by ring
      _ = 32 * c * (χ : ℝ) ^ 2 * Real.exp (liebRobinsonVel χ * |t|) *
            Real.exp (-(m : ℝ) / (2 * (χ : ℝ))) := by
          rw [← Real.exp_add]; congr 2; field_simp [hχ_pos.ne']; ring
  -- Establish `HasSum B' (heisenbergEvol A t O)` via absolute double-series reindexing
  have hsum_V_prod : Summable (fun p : ℕ × ℕ => ‖V p.1 p.2‖) := by
    let eDiag : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ :=
      { toFun := fun x => (x.2.1, x.1 - x.2.1)
        invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
        left_inv := fun ⟨m, ⟨r, hr⟩⟩ => by
          ext
          · dsimp only; omega
          · exact Fin.heq_ext_iff (by dsimp only; omega) |>.mpr rfl
        right_inv := fun ⟨r, s⟩ => Prod.ext rfl (by dsimp only; omega) }
    rw [← eDiag.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_exp_neg_div (show (0 : ℝ) < 2 * (χ : ℝ) by positivity)).mul_left
        (32 * c * (χ : ℝ) ^ 2 * Real.exp (liebRobinsonVel χ * |t|)))
    rw [tsum_fintype]
    calc ∑ r : Fin (m + 1), ‖V (eDiag ⟨m, r⟩).1 (eDiag ⟨m, r⟩).2‖
        = ∑ r ∈ Finset.range (m + 1), ‖V r (m - r)‖ := by
          change ∑ r : Fin (m + 1), ‖V r.1 (m - r.1)‖ = _
          rw [Fin.sum_univ_eq_sum_range (fun r => ‖V r (m - r)‖)]
      _ ≤ ∑ r ∈ Finset.range (m + 1),
            4 * c * Real.exp (liebRobinsonVel χ * |t|) * (2 * (r : ℝ) + 1) *
              Real.exp (-(m : ℝ) / (χ : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hrm : r + (m - r) = m := by omega
          simpa only [hrm] using hV_norm r (m - r)
      _ = 4 * c * Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-(m : ℝ) / (χ : ℝ)) *
            ∑ r ∈ Finset.range (m + 1), (2 * (r : ℝ) + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 4 * c * Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-(m : ℝ) / (χ : ℝ)) *
            (8 * (χ : ℝ) ^ 2 * Real.exp ((m : ℝ) / (2 * (χ : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_odd_le_eight_sq_exp hχ m) (by positivity)
      _ = 32 * c * (χ : ℝ) ^ 2 * Real.exp (liebRobinsonVel χ * |t|) *
            Real.exp (-(m : ℝ) / (2 * (χ : ℝ))) := by
          have hmul : Real.exp (-(m : ℝ) / (χ : ℝ)) * Real.exp ((m : ℝ) / (2 * (χ : ℝ))) =
              Real.exp (-(m : ℝ) / (2 * (χ : ℝ))) := by
            rw [← Real.exp_add]; congr 1; field_simp [hχ_pos.ne']; ring
          rw [← hmul]; ring
  have hsum_B' : Summable B' :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB'_norm
      ((summable_exp_neg_div (show (0 : ℝ) < 2 * (χ : ℝ) by positivity)).mul_left _))
  have htsum_eq : ∑' m : ℕ, B' m = heisenbergEvol A t O := by
    let eDiag : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ :=
      { toFun := fun x => (x.2.1, x.1 - x.2.1)
        invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
        left_inv := fun ⟨m, ⟨r, hr⟩⟩ => by
          ext
          · dsimp only; omega
          · exact Fin.heq_ext_iff (by dsimp only; omega) |>.mpr rfl
        right_inv := fun ⟨r, s⟩ => Prod.ext rfl (by dsimp only; omega) }
    have hV_sum : Summable (fun p : ℕ × ℕ => V p.1 p.2) := hsum_V_prod.of_norm
    have hV_sig : Summable (fun x : Σ m : ℕ, Fin (m + 1) => V x.2.1 (x.1 - x.2.1)) :=
      (eDiag.summable_iff).mpr hV_sum
    have hrow_V : ∀ r : ℕ, Summable (fun s : ℕ => V r s) := fun r => by
      refine (hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1))
        (L := SummationFilter.unconditional ℕ) fun s hs => ?_).summable
      rw [Finset.mem_range] at hs
      have hs0 : s ≠ 0 := by omega
      dsimp only [V]
      simp only [hs0, ↓reduceIte]
      rw [localProjector_eq_self_of_ge_n hi (by omega),
        localProjector_eq_self_of_ge_n hi (by omega), sub_self]
    have hrow_eq : ∀ r : ℕ, ∑' s : ℕ, V r s = heisenbergEvol A t (g r) := fun r => by
      have htele : ∀ k : ℕ, ∑ s ∈ Finset.range (k + 1), V r s =
          localProjector n i (r + k) (heisenbergEvol A t (g r)) := by
        intro k
        induction k with
        | zero => simp [V]
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk]
          have hsub : r + (k + 1) - 1 = r + k := by omega
          simp [V, hsub]
      have hzero : ∀ s : ℕ, s ∉ Finset.range (n + 1) → V r s = 0 := fun s hs => by
        rw [Finset.mem_range] at hs
        have hs0 : s ≠ 0 := by omega
        dsimp only [V]
        simp only [hs0, ↓reduceIte]
        rw [localProjector_eq_self_of_ge_n hi (by omega),
          localProjector_eq_self_of_ge_n hi (by omega), sub_self]
      rw [tsum_eq_sum hzero, htele n]
      exact localProjector_eq_self_of_ge_n hi (by omega) _
    have hstep1 : ∑' m : ℕ, B' m = ∑' p : ℕ × ℕ, V p.1 p.2 := by
      rw [← eDiag.tsum_eq]
      change ∑' m : ℕ, B' m = ∑' c : (Σ m : ℕ, Fin (m + 1)), V c.2.1 (c.1 - c.2.1)
      rw [hV_sig.tsum_sigma' (fun m => (hasSum_fintype _).summable)]
      refine tsum_congr fun m => ?_
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r => V r (m - r))]
    rw [hstep1, hV_sum.tsum_prod' hrow_V]
    simp_rw [hrow_eq]
    let Φ : QubitOp n →L[ℝ] QubitOp n :=
      (ContinuousLinearMap.mul ℝ (QubitOp n) (timeEvol A (-t))).comp
        ((ContinuousLinearMap.mul ℝ (QubitOp n)).flip (timeEvol A t))
    have hΦ_apply : ∀ X : QubitOp n, Φ X = heisenbergEvol A t X := fun X => by
      simp [Φ, heisenbergEvol_eq_timeEvol, mul_assoc]
    have hmap := Φ.map_tsum hsum_g.summable
    simp_rw [hΦ_apply] at hmap
    rw [← hmap, hsum_g.tsum_eq]
  refine isConcentrated_iff.mpr ⟨B', htsum_eq ▸ hsum_B'.hasSum,
    fun m => ⟨hB'_supp m, hB'_norm m⟩⟩

/-- Lemma `lem:evolved-concentrated-1-local` (Appendix E, lines 1028–1071, verbatim constant):
if `A` is geometrically local of range `χ ≥ 1` and `B ∈ H(c, κ, 1, 1)` with `0 ≤ c`, `0 < κ ≤ χ`,
then `e^{iAt} B e^{-iAt} ∈ H(16 K c χ^2 e^{v |t| - 1/χ}, 2 χ, 1, 1)` with universal `K = 2 e`. -/
theorem isConcentratedHam_heisenbergEvol_one_local {n χ : ℕ} {c κ : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hc : 0 ≤ c) (hκ : 0 < κ) (hκχ : κ ≤ (χ : ℝ))
    (hA : IsGeometricallyLocal n χ A) (hB : IsConcentratedHam n c κ 1 1 B) (t : ℝ) :
    IsConcentratedHam n
      (16 * (2 * Real.exp 1) * c * (χ : ℝ) ^ 2 *
        Real.exp (liebRobinsonVel χ * |t| - 1 / (χ : ℝ)))
      (2 * (χ : ℝ)) 1 1 (heisenbergEvol A t B) := by
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hχ_ge1 : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  rcases isConcentratedHam_iff.mp hB with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  refine isConcentratedHam_iff.mpr ⟨m, a, S, fun μ => heisenbergEvol A t (Hterm μ), ?_,
    fun μ => ?_, hdeg⟩
  · rw [heisenbergEvol_sum]
    exact Finset.sum_congr rfl fun μ _ => heisenbergEvol_smul_real A t (a μ) (Hterm μ)
  · rcases isConcentratedString_iff.mp (hstr μ) with ⟨centers, factors, hlat, hS, hprod, hfac⟩
    have hEq : Hterm μ = factors 0 := by rw [hprod]; simp [List.ofFn_succ]
    refine isConcentratedString_iff.mpr ⟨centers, fun j => heisenbergEvol A t (factors j),
      hlat, hS, ?_, fun j => ?_⟩
    · dsimp only; rw [hEq]; simp [List.ofFn_succ]
    · have hbase := isConcentrated_heisenbergEvol_of_isConcentrated hχ (hlat j) hc hκ hκχ hA
        (hfac j) t
      have hcle : 32 * c * (χ : ℝ) ^ 2 * Real.exp (liebRobinsonVel χ * |t|) ≤
          16 * (2 * Real.exp 1) * c * (χ : ℝ) ^ 2 *
            Real.exp (liebRobinsonVel χ * |t| - 1 / (χ : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-1 / (χ : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have hdiv : 1 / (χ : ℝ) ≤ 1 := div_le_one_of_le₀ hχ_ge1 hχ_pos.le
          rw [neg_div]; linarith
        have hsplit : Real.exp (liebRobinsonVel χ * |t| - 1 / (χ : ℝ)) =
            Real.exp (liebRobinsonVel χ * |t|) * Real.exp (-1 / (χ : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        have hnn : 0 ≤ 32 * c * (χ : ℝ) ^ 2 * Real.exp (liebRobinsonVel χ * |t|) := by positivity
        nlinarith
      exact hbase.mono (by positivity) hcle (by positivity) le_rfl

/-- Factorizing `pauliOp hX P` as an ordered list product of single-site Pauli operators. -/
private lemma pauliOp_exists_list_factors {n : ℕ} {X : Finset ℕ} (hX : X ⊆ Lattice n)
    (P : X → Fin 4) :
    ∃ (centers : Fin X.card → ℕ) (factors : Fin X.card → QubitOp n),
      (∀ j, centers j ∈ Lattice n) ∧
      X = Finset.univ.image centers ∧
      pauliOp hX P = (List.ofFn factors).prod ∧
      ∀ j, SupportedOn n {centers j} (factors j) ∧ ‖factors j‖ ≤ 1 := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, ?_, ?_, fun j => j.elim0⟩
    · ext x; simp
    · ext σ τ
      simp [pauliOp_apply, Matrix.one_apply, funext_iff]
  | insert a T ha ih =>
    have hT : T ⊆ Lattice n := (Finset.subset_insert a T).trans hX
    have haLat : a ∈ Lattice n := hX (Finset.mem_insert_self a T)
    let P' : T → Fin 4 := fun x => P ⟨x.1, Finset.mem_insert_of_mem x.2⟩
    rcases ih hT P' with ⟨cs', fs', hlat', hT_eq, hprod', hfac'⟩
    have hcard : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem ha
    let pa : QubitOp n := singleSitePauli haLat (P ⟨a, Finset.mem_insert_self a T⟩)
    have hpa_supp : SupportedOn n {a} pa := supportedOn_singleSitePauli haLat _
    have hpa_norm : ‖pa‖ ≤ 1 := (norm_singleSitePauli haLat _).le
    have hmul : pauliOp hX P = pa * pauliOp hT P' := by
      rw [pauliOp_eq_prod_singleSitePauli hX P, pauliOp_eq_prod_singleSitePauli hT P']
      have hcomm : ((insert a T : Finset ℕ) : Set ℕ).Pairwise
          (Function.onFun Commute fun x =>
            if hx : x ∈ insert a T then singleSitePauli (hX hx) (P ⟨x, hx⟩) else 1) := by
        intro u hu v hv huv
        rw [Finset.mem_coe] at hu hv
        dsimp only [Function.onFun]
        split_ifs
        exact commute_singleSitePauli (hX hu) (hX hv) huv _ _
      have hstep := Finset.noncommProd_insert_of_notMem T a
        (fun x => if hx : x ∈ insert a T then singleSitePauli (hX hx) (P ⟨x, hx⟩) else 1)
        hcomm ha
      rw [hstep]
      simp only [Finset.mem_insert_self, ↓reduceDIte]
      congr 1
      refine Finset.noncommProd_congr rfl (fun x hx => ?_) _
      have hxins : x ∈ insert a T := Finset.mem_insert_of_mem hx
      simp [hx, hxins, P']
    let eCast : Fin (insert a T).card ≃ Fin (T.card + 1) := finCongr hcard
    let cs : Fin (insert a T).card → ℕ := fun j => Fin.cases a cs' (eCast j)
    let fs : Fin (insert a T).card → QubitOp n := fun j => Fin.cases pa fs' (eCast j)
    refine ⟨cs, fs, fun j => ?_, ?_, ?_, fun j => ?_⟩
    · dsimp only [cs]; refine Fin.cases haLat hlat' (eCast j)
    · ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, cs]
      constructor
      · rintro (rfl | hxT)
        · exact ⟨eCast.symm 0, by simp⟩
        · rw [hT_eq, Finset.mem_image] at hxT
          rcases hxT with ⟨j, _, rfl⟩
          exact ⟨eCast.symm j.succ, by simp⟩
      · rintro ⟨j, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun j' => Or.inr ?_) (eCast j)
        simp only [Fin.cases_succ]
        rw [hT_eq]; exact Finset.mem_image_of_mem cs' (Finset.mem_univ j')
    · rw [hmul, hprod']
      have hlist : List.ofFn fs = pa :: List.ofFn fs' := by
        refine List.ext_getElem (by simp [hcard]) fun idx h1 h2 => ?_
        rw [List.getElem_ofFn]
        cases idx with
        | zero => simp [fs, eCast]
        | succ idx =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, fs, eCast]
          rfl
      rw [hlist, List.prod_cons]
    · dsimp only [cs, fs]
      refine Fin.cases ⟨hpa_supp, hpa_norm⟩ hfac' (eCast j)

/-- Corollary `cor:BI` (Appendix E, lines 1075–1082): if `B` is a `k`-local Hamiltonian
with effective interaction degree `d` and `A` is geometrically local of interaction range `χ ≥ 1`,
then `e^{iAt} B e^{-iAt} ∈ H(16 e^{v |t|}, χ, k, d)`. -/
theorem isConcentratedHam_heisenbergEvol_k_local {n χ k : ℕ} {d : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B)
    (t : ℝ) :
    IsConcentratedHam n (16 * Real.exp (liebRobinsonVel χ * |t|)) (χ : ℝ) k d
      (heisenbergEvol A t B) := by
  classical
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  let cLR : ℝ := 4 * Real.exp (liebRobinsonVel χ * |t|)
  have hcLR_ge1 : 1 ≤ cLR := by
    have h1 : (1 : ℝ) ≤ Real.exp (liebRobinsonVel χ * |t|) :=
      Real.one_le_exp (mul_nonneg (liebRobinsonVel_pos χ).le (abs_nonneg t))
    dsimp only [cLR]; linarith
  rcases isKLocal_iff.mp hB with ⟨B_term, rfl, hB0, hprop, hdeg⟩
  let Active : Finset (Finset ℕ) :=
    (Lattice n).powerset.filter fun X => X.Nonempty ∧ X.card ≤ k
  have hB_eq : ∑ X ∈ (Lattice n).powerset, B_term X = ∑ X ∈ Active, B_term X := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun X hX hnot => ?_
    rw [Finset.mem_filter] at hnot
    by_cases hne : X.Nonempty
    · have hgt : k < X.card := by
        by_contra hle; exact hnot ⟨hX, hne, Nat.not_lt.mp hle⟩
      exact (hprop X hX).2.2 hgt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact hB0
  have hexpX : ∀ X : {X // X ∈ Active},
      ∃ (hX : X.1 ⊆ Lattice n) (coeff : (X.1 → Fin 4) → ℝ),
        B_term X.1 = ∑ P : X.1 → Fin 4, coeff P • pauliOp hX P ∧
        ∀ P, |coeff P| ≤ ‖B_term X.1‖ := by
    intro ⟨X, hXact⟩
    have hXpow : X ∈ (Lattice n).powerset := (Finset.mem_filter.mp hXact).1
    rcases pauli_expansion_global (hprop X hXpow).2.1 with ⟨hX, c, hBeq, hcnorm, hcherm⟩
    have hreal : ∀ P, (c P : ℂ) = ((c P).re : ℂ) := fun P => by
      have hconj := hcherm (hprop X hXpow).1 P
      have him : (c P).im = 0 := by
        have := congrArg Complex.im hconj
        simp only [star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext rfl (by simp [him])
    refine ⟨hX, fun P => (c P).re, ?_, fun P => ?_⟩
    · rw [hBeq]
      refine Finset.sum_congr rfl fun P _ => ?_
      dsimp only
      conv_lhs => rw [hreal P]
      ext σ τ
      simp [Complex.real_smul]
    · dsimp only
      have hnorm_eq : |(c P).re| = ‖c P‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hreal P]
      rw [hnorm_eq]; exact hcnorm P
  choose hXsub coeff hBterm_eq hcoeff_le using hexpX
  have hunscaled : IsConcentratedHam n cLR (χ : ℝ) k ((4 : ℝ) ^ k * d)
      (heisenbergEvol A t (∑ X ∈ (Lattice n).powerset, B_term X)) := by
    let Idx := Σ X : {X // X ∈ Active}, (X.1 → Fin 4)
    let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
    refine isConcentratedHam_iff.mpr ⟨Fintype.card Idx,
      fun i => coeff (eIdx i).1 (eIdx i).2,
      fun i => (eIdx i).1.1,
      fun i => heisenbergEvol A t (pauliOp (hXsub (eIdx i).1) (eIdx i).2),
      ?_, fun i => ?_, fun l hl => ?_⟩
    · have hcomp : (∑ i : Fin (Fintype.card Idx),
            coeff (eIdx i).1 (eIdx i).2 •
              heisenbergEvol A t (pauliOp (hXsub (eIdx i).1) (eIdx i).2)) =
          ∑ x : Idx, coeff x.1 x.2 • heisenbergEvol A t (pauliOp (hXsub x.1) x.2) :=
        Equiv.sum_comp eIdx (fun x : Idx =>
          coeff x.1 x.2 • heisenbergEvol A t (pauliOp (hXsub x.1) x.2))
      dsimp only
      rw [hcomp, Fintype.sum_sigma, hB_eq, heisenbergEvol_sum, ← Finset.sum_attach Active]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [hBterm_eq X, heisenbergEvol_sum]
      exact Finset.sum_congr rfl fun P _ => heisenbergEvol_smul_real A t (coeff X P) _
    · dsimp only
      rcases eIdx i with ⟨⟨X, hXact⟩, P⟩
      have hXne : X.Nonempty := (Finset.mem_filter.mp hXact).2.1
      have hXle : X.card ≤ k := (Finset.mem_filter.mp hXact).2.2
      have hX1 : 1 ≤ X.card := Finset.card_pos.mpr hXne
      rcases pauliOp_exists_list_factors (hXsub ⟨X, hXact⟩) P with
        ⟨cs, fs, hlat, hS, hprod, hfac⟩
      have hstrX : IsConcentratedString n X.card cLR (χ : ℝ) X
          (heisenbergEvol A t (pauliOp (hXsub ⟨X, hXact⟩) P)) := by
        refine isConcentratedString_iff.mpr ⟨cs, fun j => heisenbergEvol A t (fs j),
          hlat, hS, ?_, fun j => isConcentrated_heisenbergEvol_single_sharp hχ (hlat j) hA
            (hfac j).1 (hfac j).2 t⟩
        rw [hprod]
        have hhom : ∀ {m : ℕ} (gs : Fin m → QubitOp n),
            heisenbergEvol A t (List.ofFn gs).prod =
              (List.ofFn fun j => heisenbergEvol A t (gs j)).prod := by
          intro m
          induction m with
          | zero => intro _; simp [heisenbergEvol_one]
          | succ m ihm =>
            intro gs
            rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
              heisenbergEvol_mul, ihm (fun j => gs j.succ)]
        exact hhom fs
      exact hstrX.pad hX1 hXle hcLR_ge1
    · rw [Finset.sum_filter]
      have hcomp : (∑ i : Fin (Fintype.card Idx),
            if l ∈ (eIdx i).1.1 then |coeff (eIdx i).1 (eIdx i).2| else 0) =
          ∑ x : Idx, if l ∈ x.1.1 then |coeff x.1 x.2| else 0 :=
        Equiv.sum_comp eIdx (fun x : Idx => if l ∈ x.1.1 then |coeff x.1 x.2| else 0)
      dsimp only
      rw [hcomp, Fintype.sum_sigma]
      calc ∑ X : {X // X ∈ Active}, ∑ P : X.1 → Fin 4,
              (if l ∈ X.1 then |coeff X P| else 0)
          ≤ ∑ X : {X // X ∈ Active},
              if l ∈ X.1 then (4 : ℝ) ^ k * ‖B_term X.1‖ else 0 := by
            refine Finset.sum_le_sum fun X _ => ?_
            by_cases hlX : l ∈ X.1
            · simp only [hlX, ↓reduceIte]
              have hXle : X.1.card ≤ k := (Finset.mem_filter.mp X.2).2.2
              calc ∑ P : X.1 → Fin 4, |coeff X P|
                  ≤ ∑ _P : X.1 → Fin 4, ‖B_term X.1‖ :=
                    Finset.sum_le_sum fun P _ => hcoeff_le X P
                _ = (4 : ℝ) ^ X.1.card * ‖B_term X.1‖ := by
                    simp [Finset.sum_const, Fintype.card_fin]
                _ ≤ (4 : ℝ) ^ k * ‖B_term X.1‖ := by
                    gcongr; norm_num
            · simp [hlX]
        _ = (4 : ℝ) ^ k * ∑ X ∈ Active.filter (fun X => l ∈ X), ‖B_term X‖ := by
            rw [Finset.univ_eq_attach, Finset.sum_attach Active
              (fun X => if l ∈ X then (4 : ℝ) ^ k * ‖B_term X‖ else 0),
              ← Finset.sum_filter, ← Finset.mul_sum]
        _ ≤ (4 : ℝ) ^ k * ∑ X ∈ (Lattice n).powerset.filter (fun X => l ∈ X), ‖B_term X‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun _ _ _ => norm_nonneg _) (by positivity)
            intro X hX
            rw [Finset.mem_filter] at hX ⊢
            exact ⟨(Finset.mem_filter.mp hX.1).1, hX.2⟩
        _ ≤ (4 : ℝ) ^ k * d := mul_le_mul_of_nonneg_left (hdeg l hl) (by positivity)
  have hres := hunscaled.rescale (g := (4 : ℝ)) (by norm_num)
  have hc_eq : 4 * cLR = 16 * Real.exp (liebRobinsonVel χ * |t|) := by dsimp only [cLR]; ring
  have hd_eq : (4 : ℝ) ^ k * d / (4 : ℝ) ^ k = d :=
    mul_div_cancel_left₀ d (pow_ne_zero k (by norm_num))
  rwa [hc_eq, hd_eq] at hres

/-- Concentrated Hamiltonian membership of the interaction-picture generator
`B_I(t) = -i α e^{iAt} B e^{-iAt}` for `α ≥ 0` (Appendix E, `cor:BI`). -/
theorem isConcentratedHam_interactionHam {n χ k : ℕ} {α d : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hα : 0 ≤ α)
    (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B) (t : ℝ) :
    IsConcentratedHam n (16 * Real.exp (liebRobinsonVel χ * |t|)) (χ : ℝ) k (α * d)
      (interactionHam A B α t) := by
  have hbase := isConcentratedHam_heisenbergEvol_k_local hχ hA hB t
  have h1 := hbase.smul_real α
  rw [abs_of_nonneg hα] at h1
  have h2 := h1.smul_complex_unit hk (-Complex.I) (by simp)
  have hEq : (-Complex.I) • (α • heisenbergEvol A t B) = interactionHam A B α t := by
    rw [interactionHam_eq]
    ext σ τ
    simp [Complex.real_smul, mul_assoc]
  rwa [hEq] at h2

end LiebRobinsonConcentration

end Papers.arxiv_2404_02966
