module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v1), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11552.EllipticForward

/-!
# Strong--Weak Equivalence for the Semi-Discrete Elliptic Electrode Problem

This module proves Proposition 1, establishing equivalence between the strong
Robin--Neumann boundary value problem (Eqs. `(2.1)`--`(2.4)`) and the weak variational
identity $B((u, U), (v, V); a, b) = -\sum_{l=1}^L F_l V_l$ on
$\mathbb{H} = H^1(\Omega) \oplus \mathbb{R}^L$.

## Main declarations

* `Papers.«arxiv-2404.11552».IsStrongElectrodeSolution`: strong Robin--Neumann electrode boundary
  value problem with conormal boundary flux $g_\nu \in L^2(\partial\Omega, dS)$.
* `Papers.«arxiv-2404.11552».proposition_3_1_forward`: every strong solution satisfies the weak
  variational identity (Eq. `(3.2)`).
* `Papers.«arxiv-2404.11552».proposition_3_1_converse`: every weak solution admits a conormal flux
  $g_\nu \in L^2(\partial\Omega, dS)$ solving the strong Robin--Neumann problem.

## Source correspondence

* `interacttfssample.tex`:
  Proposition 1 (Eqs. `(3.1)`--`(3.11)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11552

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

noncomputable section

section StrongWeakEquivalence

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Strong/classical Robin--Neumann electrode boundary value problem (Eqs. (1)--(2)) with
conormal boundary flux $g_\nu \in L^2(\partial\Omega, dS)$:
1. $-\nabla \cdot (a \nabla u) + b u = 0$ weakly in $\Omega$ against $H^1_0(\Omega)$;
2. Green's boundary integration-by-parts identity holds with conormal flux $g_\nu$;
3. $g_\nu = \frac{1}{2}(U_l - \gamma u)$ $dS$-a.e. on each electrode $O_l$ (Robin condition);
4. $g_\nu = 0$ $dS$-a.e. off $\bigcup_{l=1}^L O_l$ (homogeneous Neumann condition);
5. $-\int_{O_l} g_\nu \, dS = F_l$ for every electrode $l$ (total electrode flux). -/
structure IsStrongElectrodeSolution {L : ℕ} (D : ElectrodeDomain E L)
    (a b : Amb E → ℝ) (F : EuclideanSpace ℝ (Fin L))
    (w : StateSpace D) (gNu : Lp ℝ 2 (surfaceMeasure D)) : Prop where
  /-- Interior weak PDE $-\nabla \cdot (a \nabla u) + b u = 0$ against $H^1_0(\Omega)$. -/
  interior_pde : ∀ v : W1p volume D.omega 2, v ∈ w1p0Submodule volume D.omega 2 →
    (∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient v x⟫_ℝ) +
      (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value v x)) = 0
  /-- Green's conormal boundary identity on $\partial\Omega$. -/
  green_identity : ∀ v : W1p volume D.omega 2,
    (∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient v x⟫_ℝ) +
      (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value v x)) =
      ∫ x, gNu x * traceOp D v x ∂surfaceMeasure D
  /-- Robin condition $u + 2 a \partial_\nu u = U_l$ on each electrode $O_l$. -/
  robin_on_electrodes : ∀ l : Fin L,
    ∀ᵐ x ∂(surfaceMeasure D).restrict (D.electrodes l),
      gNu x = (1 / 2 : ℝ) * (w.ofLp.2 l - traceOp D w.ofLp.1 x)
  /-- Homogeneous Neumann condition $a \partial_\nu u = 0$ off the electrodes. -/
  neumann_off_electrodes :
    ∀ᵐ x ∂surfaceMeasure D, x ∉ ⋃ l : Fin L, D.electrodes l → gNu x = 0
  /-- Prescribed total flux $-\int_{O_l} a \partial_\nu u \, dS = F_l$ on each electrode. -/
  electrode_flux : ∀ l : Fin L,
    -∫ x in D.electrodes l, gNu x ∂surfaceMeasure D = F l

private lemma integral_surface_eq_sum_electrodes {L : ℕ} (D : ElectrodeDomain E L)
    {f : Amb E → ℝ} (hf : Integrable f (surfaceMeasure D))
    (hoff : ∀ᵐ x ∂surfaceMeasure D, x ∉ ⋃ l : Fin L, D.electrodes l → f x = 0) :
    ∫ x, f x ∂surfaceMeasure D = ∑ l : Fin L, ∫ x in D.electrodes l, f x ∂surfaceMeasure D := by
  have hunion_meas : MeasurableSet (⋃ l : Fin L, D.electrodes l) :=
    MeasurableSet.iUnion D.measurableSet_electrodes
  have h_eq_set : ∫ x, f x ∂surfaceMeasure D =
      ∫ x in ⋃ l : Fin L, D.electrodes l, f x ∂surfaceMeasure D := by
    rw [← integral_indicator hunion_meas]
    refine integral_congr_ae ?_
    filter_upwards [hoff] with x hx
    by_cases hmem : x ∈ ⋃ l : Fin L, D.electrodes l
    · exact (Set.indicator_of_mem hmem f).symm
    · rw [Set.indicator_of_notMem hmem, hx hmem]
  rw [h_eq_set]
  simpa using integral_biUnion_finset Finset.univ (fun l _ ↦ D.measurableSet_electrodes l)
    (fun _ _ _ _ hij ↦ D.pairwise_disjoint_electrodes hij) (fun _ _ ↦ hf.integrableOn)

private lemma w1p_gradient_zero_ae {L : ℕ} (D : ElectrodeDomain E L) :
    (W1p.gradient (0 : W1p volume D.omega 2) : Amb E → Amb E) =ᵐ[
      volume.restrict (D.omega : Set (Amb E))] 0 := by
  have h0 : W1p.gradient (0 : W1p volume D.omega 2) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  simpa [h0] using Lp.coeFn_zero (Amb E) 2 (volume.restrict (D.omega : Set (Amb E)))

private lemma w1p_value_zero_ae {L : ℕ} (D : ElectrodeDomain E L) :
    (W1p.value (0 : W1p volume D.omega 2) : Amb E → ℝ) =ᵐ[
      volume.restrict (D.omega : Set (Amb E))] 0 := by
  have h0 : W1p.value (0 : W1p volume D.omega 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  simpa [h0] using Lp.coeFn_zero ℝ 2 (volume.restrict (D.omega : Set (Amb E)))

private lemma electrode_robin_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {O : Set α} (hO_fin : μ O ≠ ∞) {g u v : Lp ℝ 2 μ} {U V : ℝ}
    (hrobin : ∀ᵐ x ∂μ.restrict O, g x = (1 / 2 : ℝ) * (U - u x)) :
    (∫ x in O, g x * v x ∂μ) +
      (1 / 2 : ℝ) * ∫ x in O, (u x - U) * (v x - V) ∂μ =
    (∫ x in O, g x ∂μ) * V := by
  have hl_int1 : IntegrableOn (fun x ↦ g x * v x) O μ :=
    ((Lp.memLp g).integrable_mul (Lp.memLp v)).integrableOn
  have hl_int2 : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * ((u x - U) * (v x - V))) O μ := by
    have hfin : Fact (μ O < ∞) := ⟨hO_fin.lt_top⟩
    have hu : MemLp (fun x ↦ u x - U) 2 (μ.restrict O) :=
      ((Lp.memLp u).restrict O).sub (memLp_const U)
    have hv : MemLp (fun x ↦ v x - V) 2 (μ.restrict O) :=
      ((Lp.memLp v).restrict O).sub (memLp_const V)
    exact (hu.integrable_mul hv).const_mul (1 / 2)
  have h_ae : (fun x ↦ g x * v x + (1 / 2 : ℝ) * ((u x - U) * (v x - V))) =ᵐ[μ.restrict O]
      fun x ↦ g x * V := by
    filter_upwards [hrobin] with x hx
    rw [hx]; ring
  rw [← integral_const_mul, ← integral_add hl_int1 hl_int2, integral_congr_ae h_ae,
    integral_mul_const]

private lemma forward_boundary_identity {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {L : ℕ} {O : Fin L → Set α} (hO_meas : ∀ l, MeasurableSet (O l))
    (hO_disj : Pairwise fun i j ↦ Disjoint (O i) (O j)) (hO_fin : ∀ l, μ (O l) ≠ ∞)
    {g u v : Lp ℝ 2 μ} {U V F : Fin L → ℝ}
    (hrobin : ∀ l, ∀ᵐ x ∂μ.restrict (O l), g x = (1 / 2 : ℝ) * (U l - u x))
    (hneumann : ∀ᵐ x ∂μ, x ∉ ⋃ l, O l → g x = 0)
    (hflux : ∀ l, -∫ x in O l, g x ∂μ = F l) :
    (∫ x, g x * v x ∂μ) +
      ∑ l : Fin L, (1 / 2 : ℝ) * ∫ x in O l, (u x - U l) * (v x - V l) ∂μ =
    -∑ l : Fin L, F l * V l := by
  have hprod_int : Integrable (fun x ↦ g x * v x) μ :=
    (Lp.memLp g).integrable_mul (Lp.memLp v)
  have hoff : ∀ᵐ x ∂μ, x ∉ ⋃ l, O l → g x * v x = 0 := by
    filter_upwards [hneumann] with x hx hmem
    rw [hx hmem, zero_mul]
  have hunion_meas : MeasurableSet (⋃ l, O l) := MeasurableSet.iUnion hO_meas
  have h_eq_set : ∫ x, g x * v x ∂μ = ∫ x in ⋃ l, O l, g x * v x ∂μ := by
    rw [← integral_indicator hunion_meas]
    refine integral_congr_ae ?_
    filter_upwards [hoff] with x hx
    by_cases hmem : x ∈ ⋃ l, O l
    · exact (Set.indicator_of_mem hmem (fun x ↦ g x * v x)).symm
    · rw [Set.indicator_of_notMem hmem (fun x ↦ g x * v x), hx hmem]
  have h_split : ∫ x, g x * v x ∂μ = ∑ l : Fin L, ∫ x in O l, g x * v x ∂μ := by
    rw [h_eq_set]
    simpa using integral_biUnion_finset Finset.univ (fun l _ ↦ hO_meas l)
      (fun _ _ _ _ hij ↦ hO_disj hij) (fun _ _ ↦ hprod_int.integrableOn)
  have hflux_sum : -∑ l : Fin L, F l * V l = ∑ l : Fin L, (-F l) * V l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h_split, ← Finset.sum_add_distrib, hflux_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hg_int_eq : ∫ x in O l, g x ∂μ = -F l := neg_eq_iff_eq_neg.mp (hflux l)
  exact (electrode_robin_integral (hO_fin l) (hrobin l)).trans (congrArg (· * V l) hg_int_eq)

/-- **Proposition 1 (forward direction)**: if $(u, U) \in \mathbb{H}$ solves
the strong Robin--Neumann electrode boundary value problem with conormal flux $g_\nu$, then
$B((u, U), (v, V); a, b) = -\sum_{l=1}^L F_l V_l$ for every $(v, V) \in \mathbb{H}$. -/
theorem proposition_3_1_forward {L : ℕ} (D : ElectrodeDomain E L)
    (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) (w : StateSpace D) (gNu : Lp ℝ 2 (surfaceMeasure D))
    (hsol : IsStrongElectrodeSolution D a b F w gNu) (z : StateSpace D) :
    dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z = fluxFunctional D F z :=
  (dotBilinForm_apply D a b ha_meas hb_meas ha_ub hb_ub w z).trans
    ((congrArg (· + _) (hsol.green_identity z.ofLp.1)).trans
      ((forward_boundary_identity D.measurableSet_electrodes D.pairwise_disjoint_electrodes
        (fun l ↦ surfaceMeasure_electrodes_ne_top D l)
        hsol.robin_on_electrodes hsol.neumann_off_electrodes hsol.electrode_flux).trans
        (fluxFunctional_apply D F z).symm))

private def converseGFun {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D)
    (x : Amb E) : ℝ :=
  ∑ l : Fin L, (D.electrodes l).indicator
    (fun y ↦ (1 / 2 : ℝ) * (w.ofLp.2 l - traceOp D w.ofLp.1 y)) x

private lemma converseGFun_memLp {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    MemLp (converseGFun D w) 2 (surfaceMeasure D) := by
  have hg_term : ∀ l : Fin L, MemLp
      ((D.electrodes l).indicator
        (fun y ↦ (1 / 2 : ℝ) * (w.ofLp.2 l - traceOp D w.ofLp.1 y))) 2
      (surfaceMeasure D) := by
    intro l
    have hsub : MemLp (fun y ↦ (1 / 2 : ℝ) * (w.ofLp.2 l - traceOp D w.ofLp.1 y)) 2
        ((surfaceMeasure D).restrict (D.electrodes l)) := by
      have hc : MemLp (fun _ : Amb E ↦ w.ofLp.2 l) 2
          ((surfaceMeasure D).restrict (D.electrodes l)) := by
        have hfin : Fact (surfaceMeasure D (D.electrodes l) < ∞) :=
          ⟨(surfaceMeasure_electrodes_ne_top D l).lt_top⟩
        exact memLp_const (w.ofLp.2 l)
      exact (hc.sub ((Lp.memLp (traceOp D w.ofLp.1)).restrict (D.electrodes l))).const_mul (1 / 2)
    exact (memLp_indicator_iff_restrict (D.measurableSet_electrodes l).nullMeasurableSet).mpr hsub
  change MemLp (fun x ↦ ∑ l ∈ (Finset.univ : Finset (Fin L)),
    (D.electrodes l).indicator
      (fun y ↦ (1 / 2 : ℝ) * (w.ofLp.2 l - traceOp D w.ofLp.1 y)) x) 2
    (surfaceMeasure D)
  induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
  | empty => simp
  | insert idx s ha ih =>
    have h_eq : (fun x ↦ ∑ l ∈ insert idx s,
        (D.electrodes l).indicator
          (fun y ↦ (1 / 2 : ℝ) * (w.ofLp.2 l - traceOp D w.ofLp.1 y)) x) =
        (D.electrodes idx).indicator
          (fun y ↦ (1 / 2 : ℝ) * (w.ofLp.2 idx - traceOp D w.ofLp.1 y)) +
        fun x ↦ ∑ l ∈ s,
          (D.electrodes l).indicator
            (fun y ↦ (1 / 2 : ℝ) * (w.ofLp.2 l - traceOp D w.ofLp.1 y)) x := by
      ext x; simp [Finset.sum_insert ha]
    rw [h_eq]
    exact (hg_term idx).add ih

private lemma converseGFun_eq_on_electrode {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D)
    (l : Fin L) {x : Amb E} (hxl : x ∈ D.electrodes l) :
    converseGFun D w x = (1 / 2 : ℝ) * (w.ofLp.2 l - traceOp D w.ofLp.1 x) := by
  dsimp [converseGFun]
  rw [Finset.sum_eq_single l]
  · exact Set.indicator_of_mem hxl _
  · intro j _ hjl
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (D.pairwise_disjoint_electrodes hjl.symm) hxl) _
  · intro hmem; exact absurd (Finset.mem_univ l) hmem

private lemma converseGFun_eq_zero_off {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D)
    {x : Amb E} (hmem : x ∉ ⋃ l : Fin L, D.electrodes l) :
    converseGFun D w x = 0 := by
  have hnot : ∀ l : Fin L, x ∉ D.electrodes l := fun l hl ↦ hmem (mem_iUnion.mpr ⟨l, hl⟩)
  dsimp [converseGFun]
  simp [hnot]

private lemma converse_green_identity {L : ℕ} (D : ElectrodeDomain E L)
    (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) (w : StateSpace D)
    (hweak : ∀ z : StateSpace D,
      dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z = fluxFunctional D F z)
    (gNu : Lp ℝ 2 (surfaceMeasure D))
    (hg_ae : (gNu : Amb E → ℝ) =ᵐ[surfaceMeasure D] converseGFun D w)
    (v : W1p volume D.omega 2) :
    (∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient v x⟫_ℝ) +
      (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value v x)) =
      ∫ x, gNu x * traceOp D v x ∂surfaceMeasure D := by
  have hw0 := hweak (WithLp.toLp 2 (v, (0 : EuclideanSpace ℝ (Fin L))))
  rw [dotBilinForm_apply, fluxFunctional_apply] at hw0
  simp only [PiLp.zero_apply, mul_zero,
    Finset.sum_const_zero, neg_zero, sub_zero] at hw0
  have hprod_int : Integrable (fun x ↦ gNu x * traceOp D v x) (surfaceMeasure D) :=
    (Lp.memLp gNu).integrable_mul (Lp.memLp (traceOp D v))
  have hoff : ∀ᵐ x ∂surfaceMeasure D,
      x ∉ ⋃ l : Fin L, D.electrodes l → gNu x * traceOp D v x = 0 := by
    filter_upwards [hg_ae] with x hxg hmem
    rw [hxg, converseGFun_eq_zero_off D w hmem, zero_mul]
  rw [integral_surface_eq_sum_electrodes D hprod_int hoff]
  have hsum_eq : ∑ l : Fin L, ∫ x in D.electrodes l, gNu x * traceOp D v x ∂surfaceMeasure D =
      -∑ l : Fin L, (1 / 2 : ℝ) *
        ∫ x in D.electrodes l,
          (traceOp D w.ofLp.1 x - w.ofLp.2 l) * traceOp D v x ∂surfaceMeasure D := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem (D.measurableSet_electrodes l)]
      with x hxg hxl
    rw [hxg, converseGFun_eq_on_electrode D w l hxl]
    ring
  linarith

private lemma converse_test_unit_lhs {L : ℕ} (D : ElectrodeDomain E L)
    (w : StateSpace D) (l : Fin L) :
    (∑ j : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes j, (traceOp D w.ofLp.1 x - w.ofLp.2 j) *
        (traceOp D (0 : W1p volume D.omega 2) x -
          (PiLp.single 2 l (1 : ℝ) : EuclideanSpace ℝ (Fin L)) j) ∂surfaceMeasure D) =
      (1 / 2 : ℝ) * ∫ x in D.electrodes l,
        (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (-1) ∂surfaceMeasure D := by
  let e_l : EuclideanSpace ℝ (Fin L) := PiLp.single 2 l 1
  change (∑ j : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes j, (traceOp D w.ofLp.1 x - w.ofLp.2 j) *
        (traceOp D (0 : W1p volume D.omega 2) x - e_l j) ∂surfaceMeasure D) =
      (1 / 2 : ℝ) * ∫ x in D.electrodes l,
        (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (-1) ∂surfaceMeasure D
  rw [Finset.sum_eq_single l]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (surfaceMeasure D))] with x hx
    rw [map_zero, hx]
    simp [e_l]
  · intro j _ hjl
    have he0 : e_l j = 0 := by simp [e_l, hjl]
    have h0 : ∫ x in D.electrodes j, (traceOp D w.ofLp.1 x - w.ofLp.2 j) *
        (traceOp D (0 : W1p volume D.omega 2) x - e_l j) ∂surfaceMeasure D = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (surfaceMeasure D))] with x hx
      rw [map_zero, hx]
      simp [he0]
    rw [h0, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ l) hmem

private lemma converse_electrode_flux {L : ℕ} (D : ElectrodeDomain E L)
    (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) (w : StateSpace D)
    (hweak : ∀ z : StateSpace D,
      dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z = fluxFunctional D F z)
    (gNu : Lp ℝ 2 (surfaceMeasure D))
    (hg_ae : (gNu : Amb E → ℝ) =ᵐ[surfaceMeasure D] converseGFun D w)
    (l : Fin L) :
    -∫ x in D.electrodes l, gNu x ∂surfaceMeasure D = F l := by
  let e_l : EuclideanSpace ℝ (Fin L) := PiLp.single 2 l 1
  have hwV := hweak (WithLp.toLp 2 ((0 : W1p volume D.omega 2), e_l))
  rw [dotBilinForm_apply, fluxFunctional_apply] at hwV
  have h0_fst : (WithLp.toLp 2 ((0 : W1p volume D.omega 2), e_l)).ofLp.1 = 0 := rfl
  have h0_snd : (WithLp.toLp 2 ((0 : W1p volume D.omega 2), e_l)).ofLp.2 = e_l := rfl
  rw [h0_fst, h0_snd] at hwV
  have hg0' : ∫ x in D.omega,
      a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient (0 : W1p volume D.omega 2) x⟫_ℝ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [w1p_gradient_zero_ae D] with x hx
    simp only [hx, Pi.zero_apply, inner_zero_right, mul_zero]
  have hv0' : ∫ x in D.omega,
      b x * (W1p.value w.ofLp.1 x * W1p.value (0 : W1p volume D.omega 2) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [w1p_value_zero_ae D] with x hx
    simp only [hx, Pi.zero_apply, mul_zero]
  have hflux_rhs : (-∑ j : Fin L, F j * e_l j) = -F l := by
    rw [Finset.sum_eq_single l]
    · simp [e_l]
    · intro j _ hjl; simp [e_l, hjl]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem
  rw [hg0', hv0', converse_test_unit_lhs D w l, hflux_rhs] at hwV
  have hg_l : ∫ x in D.electrodes l, gNu x ∂surfaceMeasure D =
      (1 / 2 : ℝ) * ∫ x in D.electrodes l,
        (w.ofLp.2 l - traceOp D w.ofLp.1 x) ∂surfaceMeasure D := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem (D.measurableSet_electrodes l)]
      with x hxg hxl
    rw [hxg, converseGFun_eq_on_electrode D w l hxl]
  have h_neg_int : ∫ x in D.electrodes l,
      (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (-1) ∂surfaceMeasure D =
      ∫ x in D.electrodes l, (w.ofLp.2 l - traceOp D w.ofLp.1 x) ∂surfaceMeasure D :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [h_neg_int, ← hg_l] at hwV
  linarith

/-- **Proposition 1 (converse direction)**: if $(u, U) \in \mathbb{H}$
satisfies the weak variational identity $B((u, U), (v, V); a, b) = -\sum_{l=1}^L F_l V_l$ for
all $(v, V) \in \mathbb{H}$, then there exists a conormal flux $g_\nu \in L^2(\partial\Omega, dS)$
making $(u, U)$ a solution of the strong Robin--Neumann electrode boundary value problem. -/
theorem proposition_3_1_converse {L : ℕ} (D : ElectrodeDomain E L)
    (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) (w : StateSpace D)
    (hweak : ∀ z : StateSpace D,
      dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z = fluxFunctional D F z) :
    ∃ gNu : Lp ℝ 2 (surfaceMeasure D), IsStrongElectrodeSolution D a b F w gNu := by
  have hg_memLp := converseGFun_memLp D w
  let gNu : Lp ℝ 2 (surfaceMeasure D) := hg_memLp.toLp (converseGFun D w)
  have hg_ae : (gNu : Amb E → ℝ) =ᵐ[surfaceMeasure D] converseGFun D w := hg_memLp.coeFn_toLp
  have h_green := converse_green_identity D a b ha_meas hb_meas ha_ub hb_ub F w hweak gNu hg_ae
  refine ⟨gNu,
    { interior_pde := fun v hv ↦ by
        rw [h_green v]
        have hker := W1p.w1p0Submodule_le_ker_frontierTrace (by norm_num)
          D.isLipschitzDomainWith D.isBounded hv
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← traceOp_def] at hker
        have htr0 : (traceOp D v : Amb E → ℝ) =ᵐ[surfaceMeasure D] 0 :=
          (congrArg (fun f : Lp ℝ 2 (surfaceMeasure D) ↦ (f : Amb E → ℝ)) hker).eventuallyEq.trans
            (Lp.coeFn_zero ℝ 2 (surfaceMeasure D))
        refine integral_eq_zero_of_ae ?_
        filter_upwards [htr0] with x hx
        rw [hx, Pi.zero_apply, mul_zero]
      green_identity := h_green
      robin_on_electrodes := fun l ↦ by
        filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem (D.measurableSet_electrodes l)]
          with x hxg hxl
        rw [hxg, converseGFun_eq_on_electrode D w l hxl]
      neumann_off_electrodes := by
        filter_upwards [hg_ae] with x hxg hmem
        rw [hxg, converseGFun_eq_zero_off D w hmem]
      electrode_flux :=
        converse_electrode_flux D a b ha_meas hb_meas ha_ub hb_ub F w hweak gNu hg_ae }⟩

end StrongWeakEquivalence

end

end Papers.arxiv_2404_11552

end
