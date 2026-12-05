module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03314.LinearStability1D
public import Papers.arxiv_2402_03314.StreamlineDiffusion1D

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `(P¹–P²)` SPLS and Upwinding Petrov–Galerkin Stability, Error Bounds, and Joint Non-Vacuity

Formalization of Sections 5.3 and 5.4, the balanced norm from Section 6.2, and a joint `H² ∩ H¹₀`
non-vacuity witness for Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».convectionOpT_p1Expand_eq`,
  `Papers.«arxiv-2402.03314».convectionOpT_mem_p2TestSpace`,
  `Papers.«arxiv-2402.03314».discOptNorm_p2TestSpace_eq_optNorm`,
  `Papers.«arxiv-2402.03314».optNorm_eq_zero_iff`,
  `Papers.«arxiv-2402.03314».existsUnique_p2SPLS`, and
  `Papers.«arxiv-2402.03314».p2SPLS_optNorm_error`: `(P¹–P²)` identity `P_h T u_h = T u_h`,
  `‖u_h‖_{*,h} = ‖u_h‖_*`, unique solvability for all `ε : ℝ` (including `ε = 0`), Theorem 5.3,
  and explicit `H²` convergence rate.
* `Papers.«arxiv-2402.03314».pgOptBilin`, `Papers.«arxiv-2402.03314».pgOptNorm`,
  `Papers.«arxiv-2402.03314».discOptSupNorm_pgTestSpace`,
  `Papers.«arxiv-2402.03314».optNorm_sq_le_pgOptNorm_sq`,
  `Papers.«arxiv-2402.03314».pgDiscretization_pgOptNorm_error`, and
  `Papers.«arxiv-2402.03314».pgDiscretization_h2_rate`: Theorem 5.4 (`m_h = 1` optimal discrete PG
  norm), Proposition 5.5 (`\label{propPG}` / `\label{eq:PG8Ineq}`), Theorem 5.6
  (`\label{thm:PGError}`), and `ε O(h) + O(h²)` rate.
* `Papers.«arxiv-2402.03314».balancedNorm`, `Papers.«arxiv-2402.03314».pgOptNorm_le_balancedNorm`,
  and `Papers.«arxiv-2402.03314».joint_nonvacuity_h2_model_witness`: Section 6.2 balanced norm
  comparison and explicit `H²(0, 1) ∩ H¹₀(0, 1)` joint witness for all model theorems.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Section 5.3 (`\label{sec:analysis-quad}`, `L1182–1210`) and `\label{SPLS4model-h}` /
  `\label{SPLS4model-h-R}` (`L794–820`): `convectionOpT_p1Expand_eq`,
  `discOptNorm_p2TestSpace_eq_optNorm`, `existsUnique_p2SPLS`, `p2SPLS_optNorm_error`,
  `p2SPLS_h2_rate`.
* Section 5.4 (`\label{ssec:PGanalysis}`, `\label{propPG}`, `\label{eq:PG8Ineq}`,
  `\label{thm:PGError}`, `L1214–1316`): `pgOptNorm`, `discOptSupNorm_pgTestSpace`,
  `optNorm_sq_le_pgOptNorm_sq`, `pgDiscretization_pgOptNorm_error`, `pgDiscretization_h2_rate`,
  `pgDiscretization_grad_and_seminorm_le`.
* Section 6.2 balanced norm (`L1578`): `balancedNorm`, `pgOptNorm_le_balancedNorm`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2402_03314

/-! ### Private Measure-Theory and Suprema Helpers -/

private lemma sr_cell_Ioo_subset_unit {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Ioo (meshNode n j.1) (meshNode n (j.1 + 1)) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (k := j.1) (by omega)).1 hx.1,
    lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (k := j.1 + 1) (by omega)).2⟩

private lemma sr_intervalIntegrable_value (u : H10Unit) :
    IntervalIntegrable (fun x ↦ TauCeti.W1p.value (u : H1Unit) x) volume 0 1 := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Lp.memLp (TauCeti.W1p.value (u : H1Unit))).integrable (by norm_num : (1 : ENNReal) ≤ 2)

private lemma sr_coeFn_sum_smul_l2Unit {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → L2Unit) :
    ((∑ i ∈ s, c i • g i : L2Unit) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∑ i ∈ s, c i * g i x := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [ih, Lp.coeFn_add (c a • g a) (∑ i ∈ s, c i • g i),
      Lp.coeFn_smul (c a) (g a)] with x hih hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih]

private lemma sr_ciSup_div_eq_of_attained {α : Type*} [Zero α] {g : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hle : ∀ v : α, v ≠ 0 → g v ≤ M)
    (hatt : M = 0 ∨ ∃ v₀ : α, v₀ ≠ 0 ∧ g v₀ = M) : (⨆ (v : α) (_ : v ≠ 0), g v) = M := by
  let h : α → ℝ := fun v ↦ ⨆ (_ : v ≠ 0), g v
  have hh_zero : h 0 = 0 := by simp [h]
  have hh_ne : ∀ {v : α}, v ≠ 0 → h v = g v := fun hv ↦ by
    have : Unique (_ ≠ (0 : α)) := ⟨⟨hv⟩, fun _ ↦ Subsingleton.elim _ _⟩
    exact ciSup_unique
  have hh_le : ∀ v : α, h v ≤ M := fun v ↦ by
    by_cases hv : v = 0
    · simpa [hv, hh_zero] using hM
    · exact hh_ne hv ▸ hle v hv
  have hbdd : BddAbove (Set.range h) := ⟨M, Set.forall_mem_range.2 hh_le⟩
  refine le_antisymm (ciSup_le hh_le) ?_
  rcases hatt with rfl | ⟨v₀, hv₀, hgv₀⟩
  · simpa [hh_zero] using le_ciSup hbdd (0 : α)
  · rw [← hgv₀, ← hh_ne hv₀]; exact le_ciSup hbdd v₀

private lemma sr_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg ha hb),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-! ### Section 5.3: `(P¹–P²)` SPLS Identity, Well-Posedness, and Error Estimate -/

/-- Exact piecewise quadratic bubble expansion of `T u_h` for `u_h ∈ C^0-P^1` (`L1189–1193`):
`T u_h = I_h(T u_h) + ∑_{i=0}^{n-1} ((c_{i+1} - c_i) / (8 n)) B_i`. -/
theorem convectionOpT_p1Expand_eq (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) :
    convectionOpT (p1Expand n hn c) =
      p1InterpH10 n hn (convectionOpT (p1Expand n hn c)) +
        ∑ i : Fin n,
          ((nodalPad n c (i.1 + 1) - nodalPad n c i.1) / (8 * (n : ℝ))) • bubbleH10 n hn i := by
  set u_h : H10Unit := p1Expand n hn c
  set Tu : H10Unit := convectionOpT u_h
  set ITu : H10Unit := p1InterpH10 n hn Tu
  set α : Fin n → ℝ := fun i ↦ (nodalPad n c (i.1 + 1) - nodalPad n c i.1) / (8 * (n : ℝ))
  set Bsum : H10Unit := ∑ i : Fin n, α i • bubbleH10 n hn i
  have hITu_eq : ITu = p1Expand n hn (fun j ↦ contRep Tu (meshNodeIcc n hn (j.1 + 1) (by omega))) :=
    p1InterpH10_eq_p1Expand n hn Tu
  have hBsum_grad_eq : TauCeti.W1p.gradient (Bsum : H1Unit) =
      ∑ i : Fin n, α i • TauCeti.W1p.gradient (bubbleH10 n hn i : H1Unit) := by
    dsimp [Bsum]
    simp_rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum,
      map_smul]
  have hBsum_grad_ae : (TauCeti.W1p.gradient (Bsum : H1Unit) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∑ i : Fin n, α i * bubbleDerivFun n i.1 x := by
    rw [hBsum_grad_eq]
    filter_upwards [sr_coeFn_sum_smul_l2Unit Finset.univ α
        (fun i ↦ TauCeti.W1p.gradient (bubbleH10 n hn i : H1Unit)),
      ae_all_iff.2 fun i : Fin n ↦ gradient_bubbleH10_ae n hn i] with x hx hg
    rw [hx]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i]
  have hnodes : ({x : ℝ | ∃ k : Fin (n + 1), x = meshNode n k.1} : Set ℝ)ᶜ ∈
      ae (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [mem_ae_iff, compl_compl, show {x : ℝ | ∃ k : Fin (n + 1), x = meshNode n k.1} =
      Set.range (fun k : Fin (n + 1) ↦ meshNode n k.1) by ext x; simp [eq_comm]]
    exact (Set.finite_range _).measure_zero _
  have hcell_val_u : ∀ (i : Fin n) {x : ℝ},
      x ∈ Ioo (meshNode n i.1) (meshNode n (i.1 + 1)) →
      contRep u_h (projIcc 0 1 zero_le_one x) =
        nodalPad n c i.1 + (x - meshNode n i.1) * p1CellSlope n c i := by
    intro i x hx
    have hx01 := sr_cell_Ioo_subset_unit hn i hx
    have hp : projIcc 0 1 zero_le_one x = ⟨x, ⟨hx01.1.le, hx01.2.le⟩⟩ :=
      Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hx01.1.le, hx01.2.le⟩))
    rw [hp]
    have hftc := integral_gradient_eq_contRep_sub u_h (meshNodeIcc n hn i.1 (by omega))
      ⟨x, ⟨hx01.1.le, hx01.2.le⟩⟩
    rw [contRep_p1Expand_meshNode n hn c (by omega)] at hftc
    simp only [meshNodeIcc_coe] at hftc
    have hae0 := ae_imp_of_ae_restrict (gradient_p1Expand_ae n hn c)
    have hae_ax : (fun s ↦ TauCeti.W1p.gradient (u_h : H1Unit) s)
        =ᵐ[volume.restrict (Ioo (meshNode n i.1) x)] fun _ ↦ p1CellSlope n c i := by
      change ∀ᵐ s ∂volume.restrict (Ioo (meshNode n i.1) x), _
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae0] with s hs hsx
      exact hs (sr_cell_Ioo_subset_unit hn i ⟨hsx.1, hsx.2.trans hx.2⟩) i
        ⟨hsx.1, hsx.2.trans hx.2⟩
    have hint_ax : ∫ s in meshNode n i.1..x, TauCeti.W1p.gradient (u_h : H1Unit) s =
        (x - meshNode n i.1) * p1CellSlope n c i := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hae_ax, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_const, smul_eq_mul]
    linarith
  have hcell_slope_ITu : ∀ i : Fin n,
      p1CellSlope n (fun j ↦ contRep Tu (meshNodeIcc n hn (j.1 + 1) (by omega))) i =
        meanVal u_h - (nodalPad n c i.1 + nodalPad n c (i.1 + 1)) / 2 := fun i ↦ by
    set d : Fin (n - 1) → ℝ := fun j ↦ contRep Tu (meshNodeIcc n hn (j.1 + 1) (by omega))
    have hpad : ∀ {k : ℕ} (hk : k ≤ n), nodalPad n d k = contRep Tu (meshNodeIcc n hn k hk) := by
      intro k hk
      rw [← contRep_p1Expand_meshNode n hn d hk, ← hITu_eq, contRep_p1InterpH10_meshNode]
    have h0i := meshNode_mem_Icc hn (k := i.1) (by omega)
    have hii := meshNode_mem_Icc hn (k := i.1 + 1) (by omega)
    have hi1 := (sr_intervalIntegrable_value u_h).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact h0i))
    have hi2 := (sr_intervalIntegrable_value u_h).mono_set
      (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact h0i)
        (by rw [uIcc_of_le zero_le_one]; exact hii))
    have hadj : ∫ s in (0 : ℝ)..meshNode n (i.1 + 1), TauCeti.W1p.value (u_h : H1Unit) s =
        (∫ s in (0 : ℝ)..meshNode n i.1, TauCeti.W1p.value (u_h : H1Unit) s) +
          ∫ s in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u_h : H1Unit) s := by
      simpa [meshNode_zero] using (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    rw [p1CellSlope_def, hpad (by omega), hpad (by omega), contRep_convectionOpT,
      contRep_convectionOpT, meshNodeIcc_coe, meshNodeIcc_coe, hadj,
      integral_p1Expand_cell n hn c i]
    have hstep : meshNode n (i.1 + 1) * meanVal u_h - meshNode n i.1 * meanVal u_h =
        meshStep n * meanVal u_h := by rw [← sub_mul, meshNode_succ_sub]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [show (meshNode n (i.1 + 1) * meanVal u_h -
        ((∫ s in (0 : ℝ)..meshNode n i.1, TauCeti.W1p.value (u_h : H1Unit) s) +
          (meshStep n / 2) * (nodalPad n c i.1 + nodalPad n c (i.1 + 1)))) -
        (meshNode n i.1 * meanVal u_h -
          ∫ s in (0 : ℝ)..meshNode n i.1, TauCeti.W1p.value (u_h : H1Unit) s) =
        meshStep n * meanVal u_h -
          (meshStep n / 2) * (nodalPad n c i.1 + nodalPad n c (i.1 + 1)) by linarith,
      meshStep_def]
    field_simp
  have hgrad_ITu_ae :
      TauCeti.W1p.gradient (ITu : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ TauCeti.W1p.gradient (p1Expand n hn
          (fun j ↦ contRep Tu (meshNodeIcc n hn (j.1 + 1) (by omega))) : H1Unit) x := by
    rw [hITu_eq]
  have hdiff_grad :
      TauCeti.W1p.gradient ((Tu - (ITu + Bsum) : H10Unit) : H1Unit) =
        TauCeti.W1p.gradient (Tu : H1Unit) -
          (TauCeti.W1p.gradient (ITu : H1Unit) + TauCeti.W1p.gradient (Bsum : H1Unit)) := by
    simp_rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_sub, Submodule.coe_add, map_sub,
      map_add]
  have hITu_ae :
      ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        ∀ k : Fin n, x ∈ Ioo (meshNode n k.1) (meshNode n (k.1 + 1)) →
          TauCeti.W1p.gradient (ITu : H1Unit) x =
            p1CellSlope n (fun j ↦ contRep Tu (meshNodeIcc n hn (j.1 + 1) (by omega))) k := by
    simpa only [hITu_eq] using gradient_p1Expand_ae n hn
      (fun j ↦ contRep Tu (meshNodeIcc n hn (j.1 + 1) (by omega)))
  have hae_zero :
      (TauCeti.W1p.gradient ((Tu - (ITu + Bsum) : H10Unit) : H1Unit) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    rw [hdiff_grad]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_sub (TauCeti.W1p.gradient (Tu : H1Unit))
        (TauCeti.W1p.gradient (ITu : H1Unit) + TauCeti.W1p.gradient (Bsum : H1Unit)),
      Lp.coeFn_add (TauCeti.W1p.gradient (ITu : H1Unit)) (TauCeti.W1p.gradient (Bsum : H1Unit)),
      gradient_convectionOpT_ae u_h, value_ae_eq_contRep u_h, hITu_ae,
      hBsum_grad_ae, hnodes] with x hx hsub hadd hTu hval hITu hBsum hnotnode
    have hx_cell : ∃ k : Fin n, x ∈ Ioo (meshNode n k.1) (meshNode n (k.1 + 1)) := by
      have hnot : ∀ k : ℕ, k ≤ n → x ≠ meshNode n k := fun k hk heq ↦
        hnotnode ⟨⟨k, Nat.lt_succ_of_le hk⟩, heq⟩
      have hfind : ∃ k : ℕ, k ≤ n ∧ x < meshNode n k :=
        ⟨n, le_rfl, by simpa [meshNode_self hn] using hx.2⟩
      let k₀ := Nat.find hfind
      have hk₀ : k₀ ≤ n ∧ x < meshNode n k₀ := Nat.find_spec hfind
      have hk₀_pos : 0 < k₀ := by
        by_contra h0; rw [show k₀ = 0 by omega, meshNode_zero] at hk₀; linarith [hx.1, hk₀.2]
      refine ⟨⟨k₀ - 1, by omega⟩, ?_, by simpa [show k₀ - 1 + 1 = k₀ by omega] using hk₀.2⟩
      have hle : meshNode n (k₀ - 1) ≤ x := not_lt.1 fun hlt ↦
        Nat.find_min hfind (by omega) ⟨by omega, hlt⟩
      exact lt_of_le_of_ne hle (Ne.symm (hnot (k₀ - 1) (by omega)))
    rcases hx_cell with ⟨k, hxk⟩
    have hBterm : (∑ i : Fin n, α i * bubbleDerivFun n i.1 x) =
        α k * genericBubbleDeriv (meshNode n k.1) (meshNode n (k.1 + 1)) x := by
      have hite : ∀ i : Fin n, α i * bubbleDerivFun n i.1 x =
          if i = k then α k * genericBubbleDeriv (meshNode n k.1) (meshNode n (k.1 + 1)) x
          else 0 := fun i ↦ by
        rw [bubbleDerivFun_eq_on_cell hn i k hxk]; split_ifs with hik <;> simp [hik]
      simp_rw [hite, Finset.sum_ite_eq', ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_univ k) h]
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hTu, hval, hcell_val_u k hxk,
      hITu k hxk, hcell_slope_ITu k, hBsum, hBterm, Pi.zero_apply]
    dsimp [α]
    rw [genericBubbleDeriv_apply, meshNode_succ_sub, p1CellSlope_def, meshStep_def]
    simp_rw [meshNode_def]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp; push_cast; ring
  have hgrad0 : TauCeti.W1p.gradient ((Tu - (ITu + Bsum) : H10Unit) : H1Unit) = 0 :=
    Lp.ext_iff.2 (hae_zero.trans (Lp.coeFn_zero _ _ _).symm)
  have hds0 : dirichletSeminorm (Tu - (ITu + Bsum)) = 0 := by
    rw [dirichletSeminorm_def, hgrad0, norm_zero]
  exact sub_eq_zero.mp ((dirichletSeminorm_eq_zero_iff _).1 hds0)

/-- In the `(P¹–P²)` discretization, `T u_h ∈ C^0-P^2` for every `u_h ∈ M_h` (`L1193`). -/
theorem convectionOpT_mem_p2TestSpace {n : ℕ} {hn : 1 ≤ n} {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) : convectionOpT u_h ∈ p2TestSpace n hn := by
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_h with ⟨c, rfl⟩
  rw [convectionOpT_p1Expand_eq n hn c, p2TestSpace_def]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (p1InterpH10_mem n hn _)) ?_
  refine Submodule.mem_sup_right (sum_mem fun i _ ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Invariance `P_h (T u_h) = T u_h` onto `V_h = C^0-P^2` for `u_h ∈ M_h` (`L1193`). -/
theorem ellipticProj_p2TestSpace_convectionOpT {n : ℕ} {hn : 1 ≤ n} {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) :
    ellipticProj (p2TestSpace n hn) (isClosed_p2TestSpace n hn) (convectionOpT u_h) =
      convectionOpT u_h :=
  ellipticProj_eq_self _ _ (convectionOpT_mem_p2TestSpace hu_h)

/-- Exact equality of discrete and continuous optimal trial norms `‖u_h‖_{*,h} = ‖u_h‖_*`
on `M_h` for `V_h = C^0-P^2` (`L1195–1197`). -/
theorem discOptNorm_p2TestSpace_eq_optNorm (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) :
    discOptNorm ε (p2TestSpace n hn) (isClosed_p2TestSpace n hn) u_h = optNorm ε u_h := by
  rw [discOptNorm_def, optNorm_def, discOptBilin_apply, optBilin_apply,
    ellipticProj_p2TestSpace_convectionOpT hu_h]

/-- Definiteness of `optNorm ε` for every `ε : ℝ` (including `ε = 0`) on `H¹₀(0, 1)`. -/
@[simp] theorem optNorm_eq_zero_iff (ε : ℝ) (u : H10Unit) : optNorm ε u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsq : ε ^ 2 * dirichletSeminorm u ^ 2 + dirichletSeminorm (convectionOpT u) ^ 2 = 0 := by
    rw [← optNorm_sq ε u, h, sq, mul_zero]
  have hTds : dirichletSeminorm (convectionOpT u) = 0 := by
    nlinarith [sq_nonneg (ε * dirichletSeminorm u), sq_nonneg (dirichletSeminorm (convectionOpT u))]
  have hT0 : convectionOpT u = 0 := (dirichletSeminorm_eq_zero_iff _).1 hTds
  have hTg : TauCeti.W1p.gradient (convectionOpT u : H1Unit) = 0 := by
    rw [hT0, Submodule.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
  have hval_ae : TauCeti.W1p.value (u : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun _ ↦ meanVal u := by
    filter_upwards [gradient_convectionOpT_ae u, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 1))]
      with x hx hz
    rw [hTg] at hx
    have h0 : (0 : ℝ) = meanVal u - TauCeti.W1p.value (u : H1Unit) x := hz.symm.trans hx
    linarith
  have hcont_const : ∀ x : Icc (0 : ℝ) 1, contRep u x = meanVal u := fun x ↦
    contRep_eq_of_value_ae continuousOn_const hval_ae x
  have hmean0 : meanVal u = 0 := by simpa [contRep_zero] using (hcont_const 0).symm
  have hrep0 : TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit) =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one ((0 : H10Unit) : H1Unit) := by
    ext x; rw [← contRep_def, hcont_const x, hmean0]; simp
  exact Subtype.ext (TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one hrep0)

/-- Nondegeneracy `∀ u_h ∈ M_h, (∀ v_h ∈ C^0-P^2, b(v_h, u_h) = 0) → u_h = 0` for all `ε : ℝ`
(including `ε = 0`, `L819`, `L1196`). -/
theorem p2TestSpace_adjointNondegenerate (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) :
    ∀ u_h ∈ p1TrialSpace n hn,
      (∀ v_h ∈ p2TestSpace n hn, cdBilin ε v_h u_h = 0) → u_h = 0 := by
  intro u_h hu_h hzero
  have hMV : p1TrialSpace n hn ≤ p2TestSpace n hn := by
    rw [p2TestSpace_def]; exact le_sup_left
  have hle : discOptNorm ε (p2TestSpace n hn) (isClosed_p2TestSpace n hn) u_h ≤ 0 :=
    discOptNorm_infsup ε hMV (isClosed_p2TestSpace n hn) hu_h (C := 0) le_rfl
      fun v_h hv_h ↦ by rw [hzero v_h hv_h, abs_zero, zero_mul]
  have h0 : optNorm ε u_h = 0 := by
    rw [← discOptNorm_p2TestSpace_eq_optNorm n hn ε hu_h]
    exact le_antisymm hle (discOptNorm_nonneg _ _ _ _)
  exact (optNorm_eq_zero_iff ε u_h).1 h0

/-- **Unique solvability of `(P¹–P²)` SPLS `\eqref{SPLS4model-h}` and simplified
`\eqref{SPLS4model-h-R}` (`L808`, `L814–820`)** for every `1 ≤ n` and every `ε : ℝ` (including
`ε = 0`). -/
theorem existsUnique_p2SPLS (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (f : L2Unit) :
    ∃! p : (p2TestSpace n hn) × (p1TrialSpace n hn),
      IsDiscreteSPLSSolution ε (p2TestSpace n hn) (p1TrialSpace n hn) f p.1.1 p.2.1 := by
  have : FiniteDimensional ℝ (p2TestSpace n hn) := finiteDimensional_p2TestSpace n hn
  have : FiniteDimensional ℝ (p1TrialSpace n hn) := finiteDimensional_p1TrialSpace n hn
  have hex := existsUnique_cdBilin_spls_of_finiteDim ε (p2TestSpace n hn) (p1TrialSpace n hn)
    (p2TestSpace_adjointNondegenerate n hn ε) f
  obtain ⟨wu, hwu, huniq⟩ := hex
  refine ⟨wu, ?_, ?_⟩
  · dsimp only
    rw [IsDiscreteSPLSSolution_def]
    exact ⟨wu.1.2, wu.2.2, fun v_h hv_h ↦ hwu.1 ⟨v_h, hv_h⟩,
      fun q_h hq_h ↦ hwu.2 ⟨q_h, hq_h⟩⟩
  · intro p hp
    rw [IsDiscreteSPLSSolution_def] at hp
    exact huniq p ⟨fun v_h ↦ hp.2.2.1 v_h.1 v_h.2, fun q_h ↦ hp.2.2.2 q_h.1 q_h.2⟩

/-- **Theorem 5.3 (`\label{sec:analysis-quad}`, `L1205–1210`)**: for `0 < ε`, `1 ≤ n`, if `u`
solves `\eqref{VF1d}` and `(w_h, u_h)` solves the `(P¹–P²)` SPLS discretization
`\eqref{SPLS4model-h}`, then `|w_h| ≤ ‖u - u_h‖_*` and
`‖u - u_h‖_* ≤ ‖u - q_h‖_*` for every `q_h ∈ M_h`. -/
theorem p2SPLS_optNorm_error (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f : L2Unit} {u : H10Unit} (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    {w_h u_h : H10Unit}
    (hsol : IsDiscreteSPLSSolution ε (p2TestSpace n hn) (p1TrialSpace n hn) f w_h u_h) :
    dirichletSeminorm w_h ≤ optNorm ε (u - u_h) ∧
      ∀ q_h ∈ p1TrialSpace n hn, optNorm ε (u - u_h) ≤ optNorm ε (u - q_h) := by
  rw [IsDiscreteSPLSSolution_def] at hsol
  rcases hsol with ⟨hw_mem, hu_mem, hw_eq, hu_eq⟩
  by_cases hn2 : 2 ≤ n
  · have : Nontrivial (p1TrialSpace n hn) := nontrivial_p1TrialSpace hn2 hn
    have hMV : p1TrialSpace n hn ≤ p2TestSpace n hn := by
      rw [p2TestSpace_def]; exact le_sup_left
    have hest := cdBilin_spls_error_estimate hε zero_lt_one (isClosed_p2TestSpace n hn)
      (isClosed_p1TrialSpace n hn)
      (fun x_h hx_h C hC hbnd ↦ by
        rw [one_mul, ← discOptNorm_p2TestSpace_eq_optNorm n hn ε hx_h]
        exact discOptNorm_infsup ε hMV (isClosed_p2TestSpace n hn) hx_h hC hbnd)
      hu hw_mem hu_mem hw_eq hu_eq
    refine ⟨hest.1, fun q_h hq_h ↦ ?_⟩
    simpa only [one_div_one, one_mul] using hest.2 q_h hq_h
  · have hn1 : n = 1 := by omega
    subst hn1
    rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_mem with ⟨cu, rfl⟩
    have hu0 : p1Expand 1 hn cu = 0 := by simp [p1Expand_def]
    refine ⟨?_, fun q_h hq_h ↦ ?_⟩
    · rw [hu0]
      have hww : dirichletSeminorm w_h ^ 2 = cdBilin ε w_h (u - 0) := by
        rw [sub_zero, ← dirichletInner_self_eq_sq, hu w_h]
        have h1 := hw_eq w_h hw_mem
        rw [hu0, map_zero, add_zero] at h1
        exact h1
      have hle : dirichletSeminorm w_h ^ 2 ≤ dirichletSeminorm w_h * optNorm ε (u - 0) := by
        calc dirichletSeminorm w_h ^ 2 = cdBilin ε w_h (u - 0) := hww
          _ ≤ |cdBilin ε w_h (u - 0)| := le_abs_self _
          _ ≤ dirichletSeminorm w_h * optNorm ε (u - 0) := abs_cdBilin_le_optNorm ε w_h (u - 0)
      nlinarith [dirichletSeminorm_nonneg w_h, optNorm_nonneg ε (u - 0)]
    · rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hq_h with ⟨cq, rfl⟩
      have hq0 : p1Expand 1 hn cq = 0 := by simp [p1Expand_def]
      rw [hu0, hq0]

/-- Infimum and nodal-interpolant form of Theorem 5.3 (`L1208`):
`‖u - u_h‖_* ≤ ⨅ q_h ∈ M_h, ‖u - q_h‖_* ≤ ‖u - u_I‖_*`. -/
theorem p2SPLS_optNorm_error_iInf_interp (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f : L2Unit} {u : H10Unit} (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    {w_h u_h : H10Unit}
    (hsol : IsDiscreteSPLSSolution ε (p2TestSpace n hn) (p1TrialSpace n hn) f w_h u_h) :
    optNorm ε (u - u_h) ≤ ⨅ q_h : p1TrialSpace n hn, optNorm ε (u - q_h.1) ∧
      (⨅ q_h : p1TrialSpace n hn, optNorm ε (u - q_h.1)) ≤
        optNorm ε (u - p1InterpH10 n hn u) := by
  have hest := (p2SPLS_optNorm_error n hn hε hu hsol).2
  have hbdd : BddBelow (Set.range fun q_h : p1TrialSpace n hn ↦ optNorm ε (u - q_h.1)) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ optNorm_nonneg _ _⟩
  exact ⟨le_ciInf fun q_h ↦ hest q_h.1 q_h.2,
    ciInf_le hbdd ⟨p1InterpH10 n hn u, p1InterpH10_mem n hn u⟩⟩

/-- Explicit `H²(0, 1) ∩ H¹₀(0, 1)` convergence rate for `(P¹–P²)` SPLS (`L1208`):
`‖u - u_h‖_* ≤ √(ε² (h / π)² + (h / π)⁴) ‖u''‖ ≤ (ε (h / π) + (h / π)²) ‖u''‖`. -/
theorem p2SPLS_h2_rate (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (u : H2Unit)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2)
    {f : L2Unit}
    (hu : ∀ v : H10Unit, cdBilin ε v ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ = rhsFunctional f v)
    {w_h u_h : H10Unit}
    (hsol : IsDiscreteSPLSSolution ε (p2TestSpace n hn) (p1TrialSpace n hn) f w_h u_h) :
    let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
    optNorm ε (u₀ - u_h) ≤
      Real.sqrt (ε ^ 2 * (meshStep n / Real.pi) ^ 2 + (meshStep n / Real.pi) ^ 4) *
        ‖h2SecondDeriv u‖ ∧
      Real.sqrt (ε ^ 2 * (meshStep n / Real.pi) ^ 2 + (meshStep n / Real.pi) ^ 4) *
          ‖h2SecondDeriv u‖ ≤
        (ε * (meshStep n / Real.pi) + (meshStep n / Real.pi) ^ 2) * ‖h2SecondDeriv u‖ := by
  dsimp only
  set u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
  set u_I : H10Unit := p1InterpH10 n hn u₀
  have h1 := (p2SPLS_optNorm_error_iInf_interp n hn hε hu hsol).1.trans
    (p2SPLS_optNorm_error_iInf_interp n hn hε hu hsol).2
  have hgrad := dirichletSeminorm_sub_p1InterpH10_le hn u hu0
  have hval := norm_value_sub_p1InterpH10_le hn u hu0
  have hT : dirichletSeminorm (convectionOpT (u₀ - u_I)) ≤
      (meshStep n / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ :=
    (dirichletSeminorm_convectionOpT_le_norm _).trans hval
  have hsq : optNorm ε (u₀ - u_I) ^ 2 ≤
      (ε ^ 2 * (meshStep n / Real.pi) ^ 2 + (meshStep n / Real.pi) ^ 4) *
        ‖h2SecondDeriv u‖ ^ 2 := by
    rw [optNorm_sq]
    have hg2 : dirichletSeminorm (u₀ - u_I) ^ 2 ≤
        ((meshStep n / Real.pi) * ‖h2SecondDeriv u‖) ^ 2 :=
      sq_le_sq.2 (by
        rw [abs_of_nonneg (dirichletSeminorm_nonneg _),
          abs_of_nonneg (mul_nonneg (div_nonneg (meshStep_pos hn).le Real.pi_pos.le)
            (norm_nonneg _))]
        exact hgrad)
    have hT2 : dirichletSeminorm (convectionOpT (u₀ - u_I)) ^ 2 ≤
        ((meshStep n / Real.pi) ^ 2 * ‖h2SecondDeriv u‖) ^ 2 :=
      sq_le_sq.2 (by
        rw [abs_of_nonneg (dirichletSeminorm_nonneg _),
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
        exact hT)
    nlinarith [sq_nonneg ε]
  have hrhs_sq : optNorm ε (u₀ - u_I) ≤
      Real.sqrt (ε ^ 2 * (meshStep n / Real.pi) ^ 2 + (meshStep n / Real.pi) ^ 4) *
        ‖h2SecondDeriv u‖ := by
    have hsq2 : optNorm ε (u₀ - u_I) ^ 2 ≤
        (Real.sqrt (ε ^ 2 * (meshStep n / Real.pi) ^ 2 + (meshStep n / Real.pi) ^ 4) *
          ‖h2SecondDeriv u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
    nlinarith [optNorm_nonneg ε (u₀ - u_I),
      mul_nonneg
        (Real.sqrt_nonneg (ε ^ 2 * (meshStep n / Real.pi) ^ 2 + (meshStep n / Real.pi) ^ 4))
        (norm_nonneg (h2SecondDeriv u))]
  refine ⟨h1.trans hrhs_sq, ?_⟩
  have hsqrt : Real.sqrt (ε ^ 2 * (meshStep n / Real.pi) ^ 2 + (meshStep n / Real.pi) ^ 4) ≤
      ε * (meshStep n / Real.pi) + (meshStep n / Real.pi) ^ 2 := by
    have hp : 0 ≤ ε * (meshStep n / Real.pi) :=
      mul_nonneg hε.le (div_nonneg (meshStep_pos hn).le Real.pi_pos.le)
    have hlin := sr_sqrt_add_le (sq_nonneg (ε * (meshStep n / Real.pi)))
      (sq_nonneg ((meshStep n / Real.pi) ^ 2))
    rw [Real.sqrt_sq hp, Real.sqrt_sq (sq_nonneg _)] at hlin
    convert hlin using 2; ring
  exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)

/-! ### Section 5.4: Upwinding Petrov–Galerkin Optimal Trial Norm and Error Estimates -/

private def srGradH10L : H10Unit →L[ℝ] L2Unit :=
  TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume unitIntervalOpen 2).toSubmodule.subtypeL

private lemma srGradH10L_apply (u : H10Unit) :
    srGradH10L u = TauCeti.W1p.gradient (u : H1Unit) := by
  rw [srGradH10L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply]

/-- Discrete optimal trial inner-product bilinear form for upwinding Petrov–Galerkin (`L1224`):
`(u, q)_{*,h} = (3 / 19) * ((ε + 2h / 3)² a₀(u, q) + a₀(P_h^{P1} T u, P_h^{P1} T q))`. -/
def pgOptBilin (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) : H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ :=
  let c : ℝ := Real.sqrt (3 / 19 : ℝ)
  let pairL : H10Unit →L[ℝ] WithLp 2 (L2Unit × L2Unit) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ L2Unit L2Unit).symm.toContinuousLinearMap.comp
      (((c * (ε + 2 * meshStep n / 3)) • srGradH10L).prod
        (c • (srGradH10L.comp
          ((ellipticProj (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn)).comp
            convectionOpT))))
  (((innerSL ℝ).comp pairL).flip.comp pairL).flip

@[simp] theorem pgOptBilin_apply (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u q : H10Unit) :
    pgOptBilin n hn ε u q =
      (3 / 19 : ℝ) *
        ((ε + 2 * meshStep n / 3) ^ 2 * dirichletInner u q +
          dirichletInner (p1InterpH10 n hn (convectionOpT u))
            (p1InterpH10 n hn (convectionOpT q))) := by
  simp only [pgOptBilin, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.prod_apply, innerSL_apply_apply, WithLp.prod_inner_apply, smul_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, srGradH10L_apply, dirichletInner_def,
    ellipticProj_p1TrialSpace_eq_p1InterpH10]
  have hsq : Real.sqrt (3 / 19 : ℝ) ^ 2 = 3 / 19 := Real.sq_sqrt (by norm_num)
  conv_rhs => rw [← hsq]
  ring

theorem pgOptBilin_symm (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u q : H10Unit) :
    pgOptBilin n hn ε u q = pgOptBilin n hn ε q u := by
  simp only [pgOptBilin_apply]
  rw [dirichletInner_symm u q,
    dirichletInner_symm (p1InterpH10 n hn (convectionOpT u))
      (p1InterpH10 n hn (convectionOpT q))]

theorem pgOptBilin_self_nonneg (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    0 ≤ pgOptBilin n hn ε u u := by
  rw [pgOptBilin_apply, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]; positivity

theorem pgOptBilin_coercive (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    (3 / 19 : ℝ) * (ε + 2 * meshStep n / 3) ^ 2 * dirichletSeminorm u ^ 2 ≤
      pgOptBilin n hn ε u u := by
  rw [pgOptBilin_apply, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]
  linarith [sq_nonneg (dirichletSeminorm (p1InterpH10 n hn (convectionOpT u)))]

/-- Upwinding Petrov–Galerkin discrete optimal trial norm (`L1224`):
`‖u‖_{*,h} = √((3 / 19) * ((ε + 2h / 3)² |u|² + |u|_{*,h}²))`. -/
def pgOptNorm (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) : ℝ :=
  Real.sqrt (pgOptBilin n hn ε u u)

theorem pgOptNorm_def (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    pgOptNorm n hn ε u = Real.sqrt (pgOptBilin n hn ε u u) := by rfl

@[simp] theorem pgOptNorm_nonneg (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    0 ≤ pgOptNorm n hn ε u := Real.sqrt_nonneg _

@[simp] theorem pgOptNorm_zero (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) : pgOptNorm n hn ε 0 = 0 := by
  simp [pgOptNorm_def]

/-- Squared PG discrete optimal trial norm identity (`L1224`):
`‖u‖_{*,h}² = (3 / 19) * ((ε + 2h / 3)² |u|² + |P_h^{P1} T u|²)`. -/
theorem pgOptNorm_sq (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    pgOptNorm n hn ε u ^ 2 =
      (3 / 19 : ℝ) *
        ((ε + 2 * meshStep n / 3) ^ 2 * dirichletSeminorm u ^ 2 +
          p1OptSeminorm n hn u ^ 2) := by
  rw [pgOptNorm_def, Real.sq_sqrt (pgOptBilin_self_nonneg n hn ε u), pgOptBilin_apply,
    dirichletInner_self_eq_sq, dirichletInner_self_eq_sq,
    p1OptSeminorm_eq_dirichletSeminorm_p1InterpH10]

private lemma cdBilin_pgLiftEquiv_eq_dirichletInner (n : ℕ) (hn : 1 ≤ n) (ε : ℝ)
    {u_h : H10Unit} (hu_h : u_h ∈ p1TrialSpace n hn) (w_h : p1TrialSpace n hn) :
    cdBilin ε (pgLiftEquiv n hn w_h : H10Unit) u_h =
      dirichletInner
        ((ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)) w_h.1 := by
  rw [cdBilin_pgLiftEquiv n hn ε w_h hu_h, ← dirichletInner_convectionOpT u_h w_h.1,
    ← dirichletInner_ellipticProj_left (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn)
      (convectionOpT u_h) w_h.2,
    ellipticProj_p1TrialSpace_eq_p1InterpH10, ← dirichletInner_smul_left, ← dirichletInner_add_left]

private lemma dirichletSeminorm_pgRieszTest (n : ℕ) (hn : 1 ≤ n) (ε : ℝ)
    {u_h : H10Unit} (hu_h : u_h ∈ p1TrialSpace n hn) :
    Real.sqrt (3 / 19 : ℝ) *
        dirichletSeminorm
          ((ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)) =
      pgOptNorm n hn ε u_h := by
  set z : H10Unit := (ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)
  have horth : dirichletInner (p1InterpH10 n hn (convectionOpT u_h)) u_h = 0 := by
    rw [← ellipticProj_p1TrialSpace_eq_p1InterpH10 n hn (convectionOpT u_h)]
    exact dirichletInner_ellipticProj_convectionOpT_self (p1TrialSpace n hn)
      (isClosed_p1TrialSpace n hn) hu_h
  have hsq : (Real.sqrt (3 / 19 : ℝ) * dirichletSeminorm z) ^ 2 = pgOptNorm n hn ε u_h ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← dirichletInner_self_eq_sq]
    dsimp [z]
    rw [dirichletInner_add_left, dirichletInner_add_right, dirichletInner_add_right,
      dirichletInner_smul_left, dirichletInner_smul_right, dirichletInner_smul_left,
      dirichletInner_smul_right, dirichletInner_symm u_h (p1InterpH10 n hn (convectionOpT u_h)),
      horth, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq, pgOptNorm_sq,
      p1OptSeminorm_eq_dirichletSeminorm_p1InterpH10]
    ring
  nlinarith [mul_nonneg (Real.sqrt_nonneg (3 / 19 : ℝ)) (dirichletSeminorm_nonneg z),
    pgOptNorm_nonneg n hn ε u_h]

private lemma abs_cdBilin_pgTestSpace_le (n : ℕ) (hn : 1 ≤ n) (ε : ℝ)
    {v_h : H10Unit} (hv_h : v_h ∈ pgTestSpace n hn)
    {u_h : H10Unit} (hu_h : u_h ∈ p1TrialSpace n hn) :
    |cdBilin ε v_h u_h| ≤ dirichletSeminorm v_h * pgOptNorm n hn ε u_h := by
  let w_h := (pgLiftEquiv n hn).symm ⟨v_h, hv_h⟩
  have hv_eq : v_h = (pgLiftEquiv n hn w_h : H10Unit) :=
    congrArg Subtype.val ((pgLiftEquiv n hn).apply_symm_apply ⟨v_h, hv_h⟩).symm
  rw [hv_eq, cdBilin_pgLiftEquiv_eq_dirichletInner n hn ε hu_h w_h,
    dirichletSeminorm_pgLiftEquiv n hn w_h, ← dirichletSeminorm_pgRieszTest n hn ε hu_h]
  have hinv : Real.sqrt (19 / 3 : ℝ) * Real.sqrt (3 / 19 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hcs := abs_dirichletInner_le
    ((ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)) w_h.1
  calc |dirichletInner ((ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h))
        w_h.1|
      ≤ dirichletSeminorm ((ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)) *
          dirichletSeminorm w_h.1 := hcs
    _ = (Real.sqrt (19 / 3 : ℝ) * dirichletSeminorm w_h.1) *
          (Real.sqrt (3 / 19 : ℝ) *
            dirichletSeminorm
              ((ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h))) := by
        calc dirichletSeminorm
              ((ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)) *
              dirichletSeminorm w_h.1
            = (Real.sqrt (19 / 3 : ℝ) * Real.sqrt (3 / 19 : ℝ)) *
                (dirichletSeminorm
                  ((ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)) *
                  dirichletSeminorm w_h.1) := by rw [hinv, one_mul]
          _ = _ := by ring

/-- **Theorem 5.4 (`L1221–1239`)**: on `M_h`, the discrete optimal supremum norm over
`V_h^{PG}` equals `pgOptNorm`:
`sup_{0 ≠ v_h ∈ V_h^{PG}} |b(v_h, u_h)| / |v_h| = √((3/19) ((ε + 2h/3)² |u_h|² + |u_h|_{*,h}²))`. -/
theorem discOptSupNorm_pgTestSpace (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) :
    discOptSupNorm ε (pgTestSpace n hn) u_h = pgOptNorm n hn ε u_h := by
  rw [discOptSupNorm_def]
  have hsub : ∀ v_h : pgTestSpace n hn, (v_h : H10Unit) ≠ 0 ↔ v_h ≠ 0 :=
    fun v_h ↦ ⟨fun h h0 ↦ h (by rw [h0]; rfl), fun h h0 ↦ h (Subtype.ext h0)⟩
  simp_rw [hsub]
  refine sr_ciSup_div_eq_of_attained (pgOptNorm_nonneg n hn ε u_h) (fun v_h hv_h ↦ ?_) ?_
  · rw [div_le_iff₀ (dirichletSeminorm_pos_iff.2 ((hsub v_h).2 hv_h)), mul_comm]
    exact abs_cdBilin_pgTestSpace_le n hn ε v_h.2 hu_h
  · by_cases h0 : pgOptNorm n hn ε u_h = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < pgOptNorm n hn ε u_h :=
        lt_of_le_of_ne (pgOptNorm_nonneg n hn ε u_h) (Ne.symm h0)
      let w₀ : H10Unit :=
        (ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)
      have hw₀_mem : w₀ ∈ p1TrialSpace n hn :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hu_h) (p1InterpH10_mem n hn _)
      let v₀ := pgLiftEquiv n hn ⟨w₀, hw₀_mem⟩
      have hw₀_ds : Real.sqrt (3 / 19 : ℝ) * dirichletSeminorm w₀ = pgOptNorm n hn ε u_h :=
        dirichletSeminorm_pgRieszTest n hn ε hu_h
      have hv₀_ds : dirichletSeminorm v₀.1 = Real.sqrt (19 / 3 : ℝ) * dirichletSeminorm w₀ :=
        dirichletSeminorm_pgLiftEquiv n hn ⟨w₀, hw₀_mem⟩
      have hw₀_pos : 0 < dirichletSeminorm w₀ := by
        nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3 / 19), hw₀_ds, hpos]
      have hv₀_pos : 0 < dirichletSeminorm v₀.1 := by
        rw [hv₀_ds]; exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hw₀_pos
      have hv₀_ne : v₀ ≠ 0 := (hsub v₀).1 (dirichletSeminorm_pos_iff.1 hv₀_pos)
      have hb_eq : cdBilin ε v₀.1 u_h =
          dirichletSeminorm w₀ * dirichletSeminorm w₀ := by
        dsimp [v₀]
        rw [cdBilin_pgLiftEquiv_eq_dirichletInner n hn ε hu_h ⟨w₀, hw₀_mem⟩,
          dirichletInner_self_eq_sq, sq]
      have hratio : |cdBilin ε v₀.1 u_h| / dirichletSeminorm v₀.1 = pgOptNorm n hn ε u_h := by
        rw [hb_eq, abs_of_nonneg (mul_nonneg hw₀_pos.le hw₀_pos.le), hv₀_ds]
        have hcalc : (dirichletSeminorm w₀ * dirichletSeminorm w₀) /
            (Real.sqrt (19 / 3 : ℝ) * dirichletSeminorm w₀) =
            Real.sqrt (3 / 19 : ℝ) * dirichletSeminorm w₀ := by
          have hs_ne : Real.sqrt (19 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
          have h1 : Real.sqrt (19 / 3 : ℝ) * Real.sqrt (3 / 19 : ℝ) = 1 := by
            rw [← Real.sqrt_mul (by norm_num)]; norm_num
          field_simp [hw₀_pos.ne', hs_ne]
          exact h1.symm
        rw [hcalc, hw₀_ds]
      exact ⟨v₀, hv₀_ne, hratio⟩

/-- Discrete inf–sup stability (`m_h = 1`) for `V_h^{PG}` under `pgOptNorm` (`L1228`, `L1264`). -/
theorem pgOptNorm_infsup (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ v_h ∈ pgTestSpace n hn, |cdBilin ε v_h u_h| ≤ C * dirichletSeminorm v_h) :
    pgOptNorm n hn ε u_h ≤ C := by
  by_cases h0 : pgOptNorm n hn ε u_h = 0
  · linarith
  · have hpos : 0 < pgOptNorm n hn ε u_h :=
      lt_of_le_of_ne (pgOptNorm_nonneg n hn ε u_h) (Ne.symm h0)
    let w₀ : H10Unit := (ε + 2 * meshStep n / 3) • u_h + p1InterpH10 n hn (convectionOpT u_h)
    have hw₀_mem : w₀ ∈ p1TrialSpace n hn :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hu_h) (p1InterpH10_mem n hn _)
    let v₀ := pgLiftEquiv n hn ⟨w₀, hw₀_mem⟩
    have htest := hbnd v₀.1 v₀.2
    have hw₀_ds : Real.sqrt (3 / 19 : ℝ) * dirichletSeminorm w₀ = pgOptNorm n hn ε u_h :=
      dirichletSeminorm_pgRieszTest n hn ε hu_h
    have hv₀_ds : dirichletSeminorm v₀.1 = Real.sqrt (19 / 3 : ℝ) * dirichletSeminorm w₀ :=
      dirichletSeminorm_pgLiftEquiv n hn ⟨w₀, hw₀_mem⟩
    have hb_eq : cdBilin ε v₀.1 u_h = dirichletSeminorm w₀ ^ 2 := by
      dsimp [v₀]
      rw [cdBilin_pgLiftEquiv_eq_dirichletInner n hn ε hu_h ⟨w₀, hw₀_mem⟩,
        dirichletInner_self_eq_sq]
    rw [hb_eq, abs_of_nonneg (sq_nonneg _), hv₀_ds] at htest
    have hw₀_pos : 0 < dirichletSeminorm w₀ := by
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3 / 19), hw₀_ds, hpos]
    have hc_ge : Real.sqrt (3 / 19 : ℝ) * dirichletSeminorm w₀ ≤ C := by
      have h1 : Real.sqrt (3 / 19 : ℝ) * Real.sqrt (19 / 3 : ℝ) = 1 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have h2 := mul_le_mul_of_nonneg_left htest (Real.sqrt_nonneg (3 / 19 : ℝ))
      have h3 : Real.sqrt (3 / 19 : ℝ) * dirichletSeminorm w₀ * dirichletSeminorm w₀ ≤
          C * dirichletSeminorm w₀ := by
        calc Real.sqrt (3 / 19 : ℝ) * dirichletSeminorm w₀ * dirichletSeminorm w₀
            = Real.sqrt (3 / 19 : ℝ) * dirichletSeminorm w₀ ^ 2 := by ring
          _ ≤ Real.sqrt (3 / 19 : ℝ) * (C * (Real.sqrt (19 / 3 : ℝ) * dirichletSeminorm w₀)) := h2
          _ = C * (Real.sqrt (3 / 19 : ℝ) * Real.sqrt (19 / 3 : ℝ)) * dirichletSeminorm w₀ := by
              ring
          _ = C * dirichletSeminorm w₀ := by rw [h1, mul_one]
      exact le_of_mul_le_mul_right h3 hw₀_pos
    rwa [hw₀_ds] at hc_ge

/-- Adjoint nondegeneracy of `(M_h, V_h^{PG})` for any `ε` with `ε + 2h / 3 ≠ 0`
(in particular for all `ε ≥ 0`). -/
theorem pgTestSpace_adjointNondegenerate (n : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hεδ : ε + 2 * meshStep n / 3 ≠ 0) :
    ∀ v_h ∈ pgTestSpace n hn, (∀ u_h ∈ p1TrialSpace n hn, cdBilin ε v_h u_h = 0) → v_h = 0 := by
  intro v_h hv_h hzero
  let w_h := (pgLiftEquiv n hn).symm ⟨v_h, hv_h⟩
  have h1 := hzero w_h.1 w_h.2
  have hv_eq : v_h = (pgLiftEquiv n hn w_h : H10Unit) :=
    congrArg Subtype.val ((pgLiftEquiv n hn).apply_symm_apply ⟨v_h, hv_h⟩).symm
  rw [hv_eq, cdBilin_pgLiftEquiv n hn ε w_h w_h.2, convectionInner_self, add_zero,
    dirichletInner_self_eq_sq, mul_eq_zero] at h1
  have hds0 : dirichletSeminorm w_h.1 = 0 := sq_eq_zero_iff.1 (h1.resolve_left hεδ)
  have hw0 : w_h = 0 := Subtype.ext ((dirichletSeminorm_eq_zero_iff w_h.1).1 hds0)
  rw [hv_eq, hw0, LinearEquiv.map_zero, Submodule.coe_zero]

/-- **Proposition 5.5 (`\label{propPG}`, `\label{eq:PG8Ineq}`, `L1243–1260`)**:
for all `0 ≤ ε`, `1 ≤ n`, and `u ∈ H¹₀(0, 1)`, `‖u‖_*² ≤ (19 / 3) ‖u‖_{*,h}²`. -/
theorem optNorm_sq_le_pgOptNorm_sq (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (u : H10Unit) :
    optNorm ε u ^ 2 ≤ (19 / 3 : ℝ) * pgOptNorm n hn ε u ^ 2 := by
  have hrel := (relateOptNorms n hn ε u).2
  rw [p1OptNorm_sq] at hrel
  have hh_pos : 0 < meshStep n := meshStep_pos hn
  have hpi_le : (meshStep n / Real.pi) ^ 2 ≤ (2 * meshStep n / 3) ^ 2 := by
    refine sq_le_sq.2 ?_
    rw [abs_of_nonneg (div_nonneg hh_pos.le Real.pi_pos.le),
      abs_of_nonneg (by positivity)]
    have hlt : (1 / Real.pi : ℝ) < 2 / 3 := by
      have := Real.pi_gt_three
      rw [one_div_lt Real.pi_pos (by norm_num)]; linarith
    calc meshStep n / Real.pi = meshStep n * (1 / Real.pi) := by ring
      _ ≤ meshStep n * (2 / 3) := mul_le_mul_of_nonneg_left hlt.le hh_pos.le
      _ = 2 * meshStep n / 3 := by ring
  have hcoef : ε ^ 2 + (meshStep n / Real.pi) ^ 2 ≤ (ε + 2 * meshStep n / 3) ^ 2 := by
    have hpos_prod : 0 ≤ 2 * ε * (2 * meshStep n / 3) := by positivity
    nlinarith
  have hpg : (19 / 3 : ℝ) * pgOptNorm n hn ε u ^ 2 =
      (ε + 2 * meshStep n / 3) ^ 2 * dirichletSeminorm u ^ 2 + p1OptSeminorm n hn u ^ 2 := by
    rw [pgOptNorm_sq]; ring
  rw [hpg]
  nlinarith [sq_nonneg (dirichletSeminorm u)]

theorem optNorm_le_sqrt_pgOptNorm (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (u : H10Unit) :
    optNorm ε u ≤ Real.sqrt (19 / 3 : ℝ) * pgOptNorm n hn ε u := by
  have hsq : optNorm ε u ^ 2 ≤ (Real.sqrt (19 / 3 : ℝ) * pgOptNorm n hn ε u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact optNorm_sq_le_pgOptNorm_sq n hn hε u
  nlinarith [optNorm_nonneg ε u,
    mul_nonneg (Real.sqrt_nonneg (19 / 3 : ℝ)) (pgOptNorm_nonneg n hn ε u)]

/-- **Theorem 5.6 (quasi-optimality, `\label{thm:PGError}`, `L1263–1267`)**: for `0 ≤ ε`, `1 ≤ n`,
if `u` solves `∀ v, b(v, u) = (f, v)` and `u_h ∈ M_h` solves the upwinding PG formulation
`\eqref{PG4model-h}`, then `‖u - u_h‖_{*,h} ≤ √(19 / 3) ‖u - p_h‖_{*,h}` for all `p_h ∈ M_h`. -/
theorem pgDiscretization_pgOptNorm_error (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {f : L2Unit} {u : H10Unit} (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    {u_h : H10Unit} (hu_h_mem : u_h ∈ p1TrialSpace n hn)
    (hu_h : ∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h) :
    ∀ p_h ∈ p1TrialSpace n hn,
      pgOptNorm n hn ε (u - u_h) ≤ Real.sqrt (19 / 3 : ℝ) * pgOptNorm n hn ε (u - p_h) := by
  have hεδ_pos : 0 < ε + 2 * meshStep n / 3 := by linarith [meshStep_pos hn]
  have hc₀_pos : 0 < Real.sqrt (19 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  by_cases hn2 : 2 ≤ n
  · have : Nontrivial (p1TrialSpace n hn) := nontrivial_p1TrialSpace hn2 hn
    have hpg := cdBilin_petrovGalerkin_error_estimate (ε := ε)
      (αQh := (3 / 19 : ℝ) * (ε + 2 * meshStep n / 3) ^ 2)
      (c₀ := Real.sqrt (19 / 3 : ℝ)) (m_h := 1) (aQh := pgOptBilin n hn ε)
      (mul_pos (by norm_num) (sq_pos_of_pos hεδ_pos)) hc₀_pos zero_lt_one
      (pgOptBilin_symm n hn ε) (pgOptBilin_coercive n hn ε)
      (fun q ↦ optNorm_le_sqrt_pgOptNorm n hn hε q)
      (isClosed_pgTestSpace n hn) (isClosed_p1TrialSpace n hn)
      (fun u_h hu_h C hC hbnd ↦ by
        rw [one_mul, ← pgOptNorm_def]; exact pgOptNorm_infsup n hn ε hu_h hC hbnd)
      (pgTestSpace_adjointNondegenerate n hn hεδ_pos.ne') hu hu_h_mem hu_h
    intro p_h hp_h
    have h1 := hpg p_h hp_h
    simp_rw [← pgOptNorm_def, one_div_one, mul_one] at h1
    exact h1
  · have hn1 : n = 1 := by omega
    subst hn1
    rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_h_mem with ⟨cu, rfl⟩
    intro p_h hp_h
    rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hp_h with ⟨cp, rfl⟩
    have hu0 : p1Expand 1 hn cu = 0 := by simp [p1Expand_def]
    have hp0 : p1Expand 1 hn cp = 0 := by simp [p1Expand_def]
    rw [hu0, hp0, sub_zero]
    have h1le : (1 : ℝ) ≤ Real.sqrt (19 / 3 : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [pgOptNorm_nonneg 1 hn ε u]

/-- Infimum and nodal-interpolant form of Theorem 5.6 (`L1266`, `L1278`):
`‖u - u_h‖_{*,h} ≤ √(19 / 3) ⨅ p_h ∈ M_h, ‖u - p_h‖_{*,h} ≤ √(19 / 3) ‖u - u_I‖_{*,h}`. -/
theorem pgDiscretization_pgOptNorm_error_iInf_interp (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {f : L2Unit} {u : H10Unit} (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    {u_h : H10Unit} (hu_h_mem : u_h ∈ p1TrialSpace n hn)
    (hu_h : ∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h) :
    pgOptNorm n hn ε (u - u_h) ≤
      Real.sqrt (19 / 3 : ℝ) * ⨅ p_h : p1TrialSpace n hn, pgOptNorm n hn ε (u - p_h.1) ∧
      (⨅ p_h : p1TrialSpace n hn, pgOptNorm n hn ε (u - p_h.1)) ≤
        pgOptNorm n hn ε (u - p1InterpH10 n hn u) := by
  have hc₀_pos : 0 < Real.sqrt (19 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hbdd : BddBelow (Set.range fun p_h : p1TrialSpace n hn ↦ pgOptNorm n hn ε (u - p_h.1)) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ pgOptNorm_nonneg _ _ _ _⟩
  refine ⟨?_, ciInf_le hbdd ⟨p1InterpH10 n hn u, p1InterpH10_mem n hn u⟩⟩
  rw [← div_le_iff₀' hc₀_pos]
  refine le_ciInf fun p_h ↦ (div_le_iff₀' hc₀_pos).2 ?_
  exact pgDiscretization_pgOptNorm_error n hn hε hu hu_h_mem hu_h p_h.1 p_h.2

/-- **Explicit `H²(0, 1) ∩ H¹₀(0, 1)` convergence rate for upwinding PG** (`\label{thm:PGError}`,
`L1270`, `L1293–1306`):
`‖u - u_h‖_{*,h} ≤ ((√2 / π) ε h + √(2 / π² + 1 / π⁴) h²) ‖u''‖`. -/
theorem pgDiscretization_h2_rate (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (u : H2Unit)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2)
    {f : L2Unit}
    (hu : ∀ v : H10Unit, cdBilin ε v ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ = rhsFunctional f v)
    {u_h : H10Unit} (hu_h_mem : u_h ∈ p1TrialSpace n hn)
    (hu_h : ∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h) :
    let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
    let h := meshStep n
    pgOptNorm n hn ε (u₀ - u_h) ≤
      ((Real.sqrt 2 / Real.pi) * ε * h +
        Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2) * ‖h2SecondDeriv u‖ := by
  dsimp only
  set u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
  set u_I : H10Unit := p1InterpH10 n hn u₀
  set h : ℝ := meshStep n
  have h1 := pgDiscretization_pgOptNorm_error n hn hε hu hu_h_mem hu_h u_I (p1InterpH10_mem n hn u₀)
  have hsq : pgOptNorm n hn ε (u₀ - u_h) ^ 2 ≤
      ((2 / Real.pi ^ 2) * ε ^ 2 * h ^ 2 + (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 4) *
        ‖h2SecondDeriv u‖ ^ 2 := by
    have hsq1 : pgOptNorm n hn ε (u₀ - u_h) ^ 2 ≤
        (19 / 3 : ℝ) * pgOptNorm n hn ε (u₀ - u_I) ^ 2 := by
      calc pgOptNorm n hn ε (u₀ - u_h) ^ 2
          ≤ (Real.sqrt (19 / 3 : ℝ) * pgOptNorm n hn ε (u₀ - u_I)) ^ 2 :=
            sq_le_sq.2 (by
              rw [abs_of_nonneg (pgOptNorm_nonneg _ _ _ _),
                abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pgOptNorm_nonneg _ _ _ _))]
              exact h1)
        _ = (19 / 3 : ℝ) * pgOptNorm n hn ε (u₀ - u_I) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hsq2 : (19 / 3 : ℝ) * pgOptNorm n hn ε (u₀ - u_I) ^ 2 =
        (ε + 2 * h / 3) ^ 2 * dirichletSeminorm (u₀ - u_I) ^ 2 +
          p1OptSeminorm n hn (u₀ - u_I) ^ 2 := by
      rw [pgOptNorm_sq]; ring
    have hgrad_le := dirichletSeminorm_sub_p1InterpH10_le hn u hu0
    have hval_le := norm_value_sub_p1InterpH10_le hn u hu0
    have hsemi_le := p1OptSeminorm_sq_le_norm_sq n hn (u₀ - u_I)
    have hgrad_sq : dirichletSeminorm (u₀ - u_I) ^ 2 ≤
        (h / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ ^ 2 := by
      have h' : dirichletSeminorm (u₀ - u_I) ^ 2 ≤ ((h / Real.pi) * ‖h2SecondDeriv u‖) ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_nonneg (dirichletSeminorm_nonneg _),
            abs_of_nonneg (mul_nonneg (div_nonneg (meshStep_pos hn).le Real.pi_pos.le)
              (norm_nonneg _))]
          exact hgrad_le)
      linarith [mul_pow (h / Real.pi) ‖h2SecondDeriv u‖ 2]
    have hval_sq : ‖TauCeti.W1p.value ((u₀ - u_I : H10Unit) : H1Unit)‖ ^ 2 ≤
        (h / Real.pi) ^ 4 * ‖h2SecondDeriv u‖ ^ 2 := by
      have h' : ‖TauCeti.W1p.value ((u₀ - u_I : H10Unit) : H1Unit)‖ ^ 2 ≤
          ((h / Real.pi) ^ 2 * ‖h2SecondDeriv u‖) ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
          exact hval_le)
      linarith [show ((h / Real.pi) ^ 2 * ‖h2SecondDeriv u‖) ^ 2 =
        (h / Real.pi) ^ 4 * ‖h2SecondDeriv u‖ ^ 2 by ring]
    have hcoef_le : (ε + 2 * h / 3) ^ 2 ≤ 2 * (ε ^ 2 + h ^ 2) := by
      have hh0 : 0 ≤ h := (meshStep_pos hn).le
      nlinarith [sq_nonneg (ε - 2 * h / 3)]
    have hterm1 : (ε + 2 * h / 3) ^ 2 * dirichletSeminorm (u₀ - u_I) ^ 2 ≤
        2 * (ε ^ 2 + h ^ 2) * ((h / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ ^ 2) :=
      mul_le_mul hcoef_le hgrad_sq (sq_nonneg _) (by positivity)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have halg : 2 * (ε ^ 2 + h ^ 2) * ((h / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ ^ 2) +
        (h / Real.pi) ^ 4 * ‖h2SecondDeriv u‖ ^ 2 =
        ((2 / Real.pi ^ 2) * ε ^ 2 * h ^ 2 + (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 4) *
          ‖h2SecondDeriv u‖ ^ 2 := by
      field_simp; ring
    linarith [hsq1, hsq2, hsemi_le, hterm1, hval_sq, halg]
  have hsqrt : Real.sqrt
      ((2 / Real.pi ^ 2) * ε ^ 2 * h ^ 2 + (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 4) ≤
      (Real.sqrt 2 / Real.pi) * ε * h + Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2 := by
    have hh0 : 0 ≤ h := (meshStep_pos hn).le
    have ha : (2 / Real.pi ^ 2) * ε ^ 2 * h ^ 2 = ((Real.sqrt 2 / Real.pi) * ε * h) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    have hb : (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 4 =
        (Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hlin := sr_sqrt_add_le
      (sq_nonneg ((Real.sqrt 2 / Real.pi) * ε * h))
      (sq_nonneg (Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2))
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hlin
    rwa [ha, hb]
  have hsq' : pgOptNorm n hn ε (u₀ - u_h) ^ 2 ≤
      (((Real.sqrt 2 / Real.pi) * ε * h +
        Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2) * ‖h2SecondDeriv u‖) ^ 2 := by
    have hsq_coeff :
        (2 / Real.pi ^ 2) * ε ^ 2 * h ^ 2 + (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 4 ≤
        ((Real.sqrt 2 / Real.pi) * ε * h +
          Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2) ^ 2 := by
      have hh0 : 0 ≤ h := (meshStep_pos hn).le
      have hsq_s : (Real.sqrt ((2 / Real.pi ^ 2) * ε ^ 2 * h ^ 2 +
          (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 4)) ^ 2 ≤
          ((Real.sqrt 2 / Real.pi) * ε * h +
            Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2) ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
          exact hsqrt)
      rwa [Real.sq_sqrt (by positivity)] at hsq_s
    calc pgOptNorm n hn ε (u₀ - u_h) ^ 2
        ≤ ((2 / Real.pi ^ 2) * ε ^ 2 * h ^ 2 + (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 4) *
            ‖h2SecondDeriv u‖ ^ 2 := hsq
      _ ≤ ((Real.sqrt 2 / Real.pi) * ε * h +
            Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2) ^ 2 *
            ‖h2SecondDeriv u‖ ^ 2 := mul_le_mul_of_nonneg_right hsq_coeff (sq_nonneg _)
      _ = _ := by ring
  have hh0 : 0 ≤ h := (meshStep_pos hn).le
  nlinarith [pgOptNorm_nonneg n hn ε (u₀ - u_h),
    mul_nonneg (by positivity : 0 ≤ (Real.sqrt 2 / Real.pi) * ε * h +
      Real.sqrt (2 / Real.pi ^ 2 + 1 / Real.pi ^ 4) * h ^ 2) (norm_nonneg (h2SecondDeriv u))]

/-- Explicit `|u - u_h|` and `|u - u_h|_{*,h}` consequence of Theorem 5.6 (`L1309`):
`(ε + 2h / 3) |u - u_h| + |P_h^{P1} T(u - u_h)| ≤ √(38 / 3) ‖u - u_h‖_{*,h}`. -/
theorem pgDiscretization_grad_and_seminorm_le (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (v : H10Unit) :
    (ε + 2 * meshStep n / 3) * dirichletSeminorm v + p1OptSeminorm n hn v ≤
      Real.sqrt (38 / 3 : ℝ) * pgOptNorm n hn ε v := by
  have hh0 : 0 ≤ meshStep n := (meshStep_pos hn).le
  have h1 : 0 ≤ (ε + 2 * meshStep n / 3) * dirichletSeminorm v :=
    mul_nonneg (by linarith) (dirichletSeminorm_nonneg v)
  have h2 : 0 ≤ p1OptSeminorm n hn v := p1OptSeminorm_nonneg n hn v
  have hsq : ((ε + 2 * meshStep n / 3) * dirichletSeminorm v + p1OptSeminorm n hn v) ^ 2 ≤
      (Real.sqrt (38 / 3 : ℝ) * pgOptNorm n hn ε v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), pgOptNorm_sq]
    have hcs : ((ε + 2 * meshStep n / 3) * dirichletSeminorm v + p1OptSeminorm n hn v) ^ 2 ≤
        2 * (((ε + 2 * meshStep n / 3) * dirichletSeminorm v) ^ 2 + p1OptSeminorm n hn v ^ 2) := by
      nlinarith [sq_nonneg ((ε + 2 * meshStep n / 3) * dirichletSeminorm v - p1OptSeminorm n hn v)]
    nlinarith [mul_pow (ε + 2 * meshStep n / 3) (dirichletSeminorm v) 2]
  nlinarith [add_nonneg h1 h2,
    mul_nonneg (Real.sqrt_nonneg (38 / 3 : ℝ)) (pgOptNorm_nonneg n hn ε v)]

/-! ### Section 6.2 Balanced Norm and Joint `H² ∩ H¹₀` Non-Vacuity Witness -/

/-- Mixed balanced norm `‖u‖_B = √((ε + δ)² |u|² + ‖u‖_{L²(0, 1)}²)` (`L1578`). -/
def balancedNorm (ε δ : ℝ) (u : H10Unit) : ℝ :=
  Real.sqrt ((ε + δ) ^ 2 * dirichletSeminorm u ^ 2 + ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2)

theorem balancedNorm_def (ε δ : ℝ) (u : H10Unit) :
    balancedNorm ε δ u =
      Real.sqrt ((ε + δ) ^ 2 * dirichletSeminorm u ^ 2 +
        ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2) := by
  rfl

@[simp] theorem balancedNorm_nonneg (ε δ : ℝ) (u : H10Unit) : 0 ≤ balancedNorm ε δ u :=
  Real.sqrt_nonneg _

theorem balancedNorm_sq (ε δ : ℝ) (u : H10Unit) :
    balancedNorm ε δ u ^ 2 =
      (ε + δ) ^ 2 * dirichletSeminorm u ^ 2 + ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 := by
  rw [balancedNorm_def, Real.sq_sqrt (by positivity)]

/-- Domination `‖u‖_{*,h} ≤ √(3 / 19) ‖u‖_B` with `δ = 2h / 3` (`L1158`, `L1224`, `L1578`). -/
theorem pgOptNorm_le_balancedNorm (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    pgOptNorm n hn ε u ≤ Real.sqrt (3 / 19 : ℝ) * balancedNorm ε (2 * meshStep n / 3) u := by
  have hsq : pgOptNorm n hn ε u ^ 2 ≤
      (Real.sqrt (3 / 19 : ℝ) * balancedNorm ε (2 * meshStep n / 3) u) ^ 2 := by
    rw [pgOptNorm_sq, mul_pow, Real.sq_sqrt (by norm_num), balancedNorm_sq]
    have hweak := p1OptSeminorm_sq_le_norm_sq n hn u
    nlinarith
  nlinarith [pgOptNorm_nonneg n hn ε u,
    mul_nonneg (Real.sqrt_nonneg (3 / 19 : ℝ)) (balancedNorm_nonneg ε (2 * meshStep n / 3) u)]

/-- **Joint `H²(0, 1) ∩ H¹₀(0, 1)` non-vacuity check** for `n = 2`, `ε = 1`, `u(x) = x(1 - x)`,
and `f(x) = 2 + (1 - 2x)`: `u ≠ 0` jointly satisfies the continuous `VF1d` model problem and yields
unique `(P¹–P²)` SPLS, linear Galerkin, upwinding Petrov–Galerkin, and streamline-diffusion
solutions satisfying all headline error bounds simultaneously. -/
theorem joint_nonvacuity_h2_model_witness :
    ∃ (u : H2Unit)
      (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2)
      (f : L2Unit),
      let hn : 1 ≤ 2 := by decide
      let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
      u₀ ≠ 0 ∧
      (∀ v : H10Unit, cdBilin 1 v u₀ = rhsFunctional f v) ∧
      (∃! p : (p2TestSpace 2 hn) × (p1TrialSpace 2 hn),
        IsDiscreteSPLSSolution 1 (p2TestSpace 2 hn) (p1TrialSpace 2 hn) f p.1.1 p.2.1) ∧
      (∃! u_lin : H10Unit, u_lin ∈ p1TrialSpace 2 hn ∧
        ∀ v_h ∈ p1TrialSpace 2 hn, cdBilin 1 v_h u_lin = rhsFunctional f v_h) ∧
      (∃! u_pg : H10Unit, u_pg ∈ p1TrialSpace 2 hn ∧
        ∀ v_h ∈ pgTestSpace 2 hn, cdBilin 1 v_h u_pg = rhsFunctional f v_h) ∧
      (∃! u_sd : H10Unit, u_sd ∈ p1TrialSpace 2 hn ∧
        ∀ w_h ∈ p1TrialSpace 2 hn,
          sdBilin 2 hn 1 (fun _ ↦ 2 * meshStep 2 / 3) w_h u_sd =
            sdRhs 2 hn (fun _ ↦ 2 * meshStep 2 / 3) f w_h) := by
  let g : ℝ → ℝ := fun x ↦ x * (1 - x)
  have hg_cd : ContDiffOn ℝ 2 g (Ioo 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hg_d1 : deriv g = fun x ↦ 1 - 2 * x := by
    ext x
    have hd : HasDerivAt g (1 - 2 * x) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      exact (h1.mul h2).congr_deriv (by ring)
    exact hd.deriv
  have hg_d2 : iteratedDeriv 2 g = fun _ ↦ (-2 : ℝ) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg_d1]
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
    exact hd.deriv
  have hmem0 : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MeasureTheory.memLp_unitInterval_of_continuousOn
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hmem1 : MemLp (deriv g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hg_d1]
    exact MeasureTheory.memLp_unitInterval_of_continuousOn
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hmem2 : MemLp (iteratedDeriv 2 g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hg_d2]
    exact MeasureTheory.memLp_unitInterval_of_continuousOn continuousOn_const
  obtain ⟨(u : H2Unit), hu_val, _, _⟩ :=
    TauCeti.Wkp.exists_two_of_contDiffOn hg_cd hmem0 hmem1 hmem2
  let u1 : H1Unit := TauCeti.Wkp.lowerOrder 1 u
  have hu0_val : TauCeti.W1p.value u1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
    rw [TauCeti.Wkp.value_lowerOrder_one]; exact hu_val
  have hu0_h1 : u1 ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero
      (by norm_num : (2 : ENNReal) ≠ ⊤) zero_lt_one, TauCeti.W1p.intervalTraceL_apply]
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    have ha := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
      u1 hg_cont hu0_val (left_mem_Icc.2 zero_le_one)
    have hb := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
      u1 hg_cont hu0_val (right_mem_Icc.2 zero_le_one)
    ext
    · exact ha.trans (by dsimp [g]; norm_num)
    · exact hb.trans (by dsimp [g]; norm_num)
  have hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := hu0_h1
  let f : L2Unit :=
    -((1 : ℝ) • h2SecondDeriv u) + TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u : H1Unit)
  let hn : 1 ≤ 2 := by decide
  let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
  have hsol_cont : ∀ v : H10Unit, cdBilin 1 v u₀ = rhsFunctional f v :=
    (cdBilin_eq_rhsFunctional_iff 1 u hu0 f).2 rfl
  have hu0_ne : u₀ ≠ 0 := by
    intro h0
    have hrep := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
      u1 (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
      hu0_val (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    have hval0 : contRep u₀ ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by rw [h0]; simp
    rw [contRep_def] at hval0
    have hmid : (1 / 2 : ℝ) * (1 - 1 / 2) = 0 := (hrep.symm).trans hval0
    norm_num at hmid
  refine ⟨u, hu0, f, hu0_ne, hsol_cont, existsUnique_p2SPLS 2 hn 1 f,
    existsUnique_dVF zero_lt_one 2 hn f,
    existsUnique_pgDiscretization 2 hn (by linarith [meshStep_pos hn]) f,
    existsUnique_sdDiscretization 2 hn (by linarith [meshStep_pos hn]) f⟩

end Papers.arxiv_2402_03314

end
