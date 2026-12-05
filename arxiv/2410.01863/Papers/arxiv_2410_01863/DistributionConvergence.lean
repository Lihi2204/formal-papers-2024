module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.BoltzmannConvergence

/-!
# Convergence of Uniform Path Distributions (Theorems 5.5, 5.6, and Repaired 5.7)

Formalizes the convergence theorems for uniform path distributions `uniformProbMeasure x k` in
Section 5 (`thr:8`, `thr:9`, and repaired `thr:10`) of
`2024-FCT-arxiv.tex`, under standard Lean axioms.

## Main declarations

* Uniform probability measure wrapper and umbrella spectral-radius property:
  `WeightedDigraph.uniformProbMeasure`, `WeightedDigraph.uniformProbMeasure_def`,
  `WeightedDigraph.coe_uniformProbMeasure`, `WeightedDigraph.gamma_eq_spectralRadius_of_isUmbrella`.
* Theorem 5.5 (`thr:8`, aperiodic accessible case):
  `WeightedDigraph.tendsto_uniformMeasure_upCylinder_of_aperiodic`,
  `WeightedDigraph.tendsto_uniformMeasure_of_aperiodic`.
* Theorem 5.6 (`thr:9`, strongly connected case):
  `WeightedDigraph.spannedUmbrellaVertices_eq_univ_of_isStronglyConnected`,
  `WeightedDigraph.tendsto_uniformMeasure_upCylinder_of_isStronglyConnected`,
  `WeightedDigraph.tendsto_uniformMeasure_of_isStronglyConnected`,
  `WeightedDigraph.tendsto_uniformMeasure_completeCocycle_of_isStronglyConnected`.
* Theorem 5.7 (`thr:10`, general umbrella digraphs and basic classes):
  `WeightedDigraph.umbrellaBeta`, `WeightedDigraph.umbrellaBeta_def`,
  `WeightedDigraph.umbrellaBeta_apply`, `WeightedDigraph.umbrellaBeta_add_period`,
  `WeightedDigraph.umbrellaBeta_add_mul_period`, `WeightedDigraph.umbrellaBeta_mod`,
  `WeightedDigraph.umbrellaBeta_pos`, `WeightedDigraph.tendsto_uniformMeasure_subseq`,
  `WeightedDigraph.tendsto_uniformMeasure_iff_of_isUmbrella`,
  `WeightedDigraph.tendsto_uniformMeasure_infPath_iff_of_isUmbrella`,
  `WeightedDigraph.tendsto_uniformMeasure_of_mem_basicClass`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### 1. Uniform probability measure wrapper and umbrella local spectral radius -/

section WrapperAndUmbrellaGamma

variable {V : Type*}

/-- `ProbabilityMeasure` wrapper for `W.uniformMeasure x k` (using a Dirac fallback when
`W.gamma x = 0`). -/
noncomputable def uniformProbMeasure [Fintype V] [MeasurableSpace V]
    (W : WeightedDigraph V) (x : V) (k : ℕ) :
    ProbabilityMeasure (PathSpace W x) := by
  classical
  exact ⟨if 0 < W.gamma x then W.uniformMeasure x k
    else Measure.dirac (ofFinPath ⟨FinPath.single W x, FinPath.single_initial W x⟩), by
      split_ifs with hγ
      · exact isProbabilityMeasure_uniformMeasure W x hγ k
      · infer_instance⟩

theorem uniformProbMeasure_def [Fintype V] [MeasurableSpace V]
    (W : WeightedDigraph V) (x : V) (k : ℕ) :
    W.uniformProbMeasure x k = by
      classical
      exact ⟨if 0 < W.gamma x then W.uniformMeasure x k
        else Measure.dirac (ofFinPath ⟨FinPath.single W x, FinPath.single_initial W x⟩), by
          split_ifs with hγ
          · exact isProbabilityMeasure_uniformMeasure W x hγ k
          · infer_instance⟩ := by rfl

theorem coe_uniformProbMeasure [Fintype V] [MeasurableSpace V]
    (W : WeightedDigraph V) (x : V) (hγ : 0 < W.gamma x) (k : ℕ) :
    (W.uniformProbMeasure x k : Measure (PathSpace W x)) = W.uniformMeasure x k := by
  rw [uniformProbMeasure_def]
  change (if 0 < W.gamma x then W.uniformMeasure x k
    else Measure.dirac (ofFinPath ⟨FinPath.single W x, FinPath.single_initial W x⟩)) =
    W.uniformMeasure x k
  simp [hγ]

/-- In any umbrella weighted digraph `W`, `W.gamma x = W.spectralRadius` for every vertex `x`. -/
theorem gamma_eq_spectralRadius_of_isUmbrella [Fintype V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (x : V) : W.gamma x = W.spectralRadius := by
  classical
  obtain ⟨D, hD_fin, b, hbD, hxb⟩ := exists_basicClass_hasAccess_of_isUmbrella hW x
  have hD : W.IsBasicClass D := (W.mem_basicClassFinset_iff D).mp hD_fin
  have hDfin : W.IsFinalClass D := (((W.isUmbrella_def).mp hW).2 D).mp hD
  obtain ⟨hDacc, hDset⟩ := isFinalClass_iff_isFinalSet.mp hDfin
  have hacc_eq : W.accessibleVertices b = D := by
    ext y
    rw [W.mem_accessibleVertices_iff]
    constructor
    · intro hby
      exact (W.isFinalSet_def D).mp hDset b hbD y hby
    · intro hyD
      exact ((W.communicates_def b y).mp
        ((W.mem_accessClass_iff b y).mp (hDacc.eq_accessClass hbD ▸ hyD))).1
  let _ : Fintype (W.accessibleVertices b) := Fintype.ofFinite _
  let _ : Fintype D := Fintype.ofFinite _
  let e : W.accessibleVertices b ≃ D :=
    ⟨fun y ↦ ⟨y.1, hacc_eq ▸ y.2⟩, fun y ↦ ⟨y.1, hacc_eq.symm ▸ y.2⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hγb : W.gamma b = W.spectralRadius := by
    rw [W.gamma_def b]
    have hsr : (W.subdigraph (W.accessibleVertices b)).spectralRadius =
        (W.subdigraph D).spectralRadius :=
      spectralRadius_eq_of_equiv e fun _ _ ↦ by simp [e, subdigraph_weight]
    convert hsr.trans (((W.isBasicClass_iff_of_fintype D).mp hD).2)
  exact le_antisymm (W.gamma_le_spectralRadius x) (hγb ▸ gamma_le_of_hasAccess hxb)

end WrapperAndUmbrellaGamma

/-! ### 2. Private asymptotics and path-space helpers -/

section PrivateHelpers

private theorem tendsto_atTop_of_mod_subseq {d : ℕ} (hd : 0 < d) {f : ℕ → ℝ} {L : ℝ}
    (hf : ∀ i : Fin d, Tendsto (fun m : ℕ ↦ f (m * d + i.1)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  simp_rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  choose M hM using fun i : Fin d ↦ hf i ε hε
  let M₀ : ℕ := Finset.univ.sup M
  refine ⟨M₀ * d, fun k hk ↦ ?_⟩
  have hdiv : M₀ ≤ k / d := (Nat.le_div_iff_mul_le hd).mpr hk
  let i : Fin d := ⟨k % d, Nat.mod_lt k hd⟩
  have hk_eq : k / d * d + i.1 = k := by
    rw [mul_comm]
    exact Nat.div_add_mod k d
  rw [← hk_eq]
  exact hM i (k / d) (le_trans (Finset.le_sup (Finset.mem_univ i)) hdiv)

private theorem tendsto_shift_add_atTop {f : ℕ → ℝ} {L : ℝ} (K : ℕ)
    (hf : Tendsto (fun m : ℕ ↦ f (m + K)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hf ε hε
  refine ⟨M + K, fun m hm ↦ ?_⟩
  have h1 := hM (m - K) (by omega)
  rwa [Nat.sub_add_cancel (by omega : K ≤ m)] at h1

private theorem tendsto_choose_sub_div_choose (l d : ℕ) :
    Tendsto (fun k : ℕ ↦ (Nat.choose (k - l) d : ℝ) / (Nat.choose k d : ℝ)) atTop (𝓝 1) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hinv : ∀ c : ℝ, Tendsto (fun k : ℕ ↦ (1 : ℝ) - c / (k : ℝ)) atTop (𝓝 1) := fun c ↦ by
      have hc : Tendsto (fun k : ℕ ↦ c * (k : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := c)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hc
    have hfac : Tendsto (fun k : ℕ ↦ ((k : ℝ) - (l : ℝ) - (d : ℝ)) / ((k : ℝ) - (d : ℝ)))
        atTop (𝓝 1) := by
      have hq : Tendsto (fun k : ℕ ↦ ((1 : ℝ) - ((l : ℝ) + (d : ℝ)) / (k : ℝ)) /
          ((1 : ℝ) - (d : ℝ) / (k : ℝ))) atTop (𝓝 ((1 : ℝ) / 1)) :=
        (hinv ((l : ℝ) + (d : ℝ))).div (hinv (d : ℝ)) one_ne_zero
      rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop (l + d + 1)] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkd : (k : ℝ) - (d : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_lt.mpr (by omega : d < k)).ne'
      field_simp [hk0, hkd]
      ring
    refine (by simpa using ih.mul hfac :
        Tendsto (fun k : ℕ ↦
            ((Nat.choose (k - l) d : ℝ) / (Nat.choose k d : ℝ)) *
              (((k : ℝ) - (l : ℝ) - (d : ℝ)) / ((k : ℝ) - (d : ℝ))))
          atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (l + d + 1)] with k hk
    have hrel1 : ((Nat.choose (k - l) (d + 1) : ℝ) * ((d : ℝ) + 1)) =
        (Nat.choose (k - l) d : ℝ) * ((k : ℝ) - (l : ℝ) - (d : ℝ)) := by
      have h1 := congr_arg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (k - l) d)
      push_cast [Nat.cast_sub (by omega : l ≤ k), Nat.cast_sub (by omega : d ≤ k - l)] at h1
      linarith
    have hrel2 : ((Nat.choose k (d + 1) : ℝ) * ((d : ℝ) + 1)) =
        (Nat.choose k d : ℝ) * ((k : ℝ) - (d : ℝ)) := by
      have h2 := congr_arg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq k d)
      push_cast [Nat.cast_sub (by omega : d ≤ k)] at h2
      linarith
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hc1 : (Nat.choose k d : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega : d ≤ k))).ne'
    have hc2 : (Nat.choose k (d + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega : d + 1 ≤ k))).ne'
    have hkd : (k : ℝ) - (d : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_lt.mpr (by omega : d < k)).ne'
    have h1' : (Nat.choose (k - l) (d + 1) : ℝ) =
        (Nat.choose (k - l) d : ℝ) * ((k : ℝ) - (l : ℝ) - (d : ℝ)) / ((d : ℝ) + 1) :=
      (eq_div_iff hd1).mpr hrel1
    have h2' : (Nat.choose k (d + 1) : ℝ) =
        (Nat.choose k d : ℝ) * ((k : ℝ) - (d : ℝ)) / ((d : ℝ) + 1) :=
      (eq_div_iff hd1).mpr hrel2
    rw [h1', h2']
    field_simp [hd1, hc1, hc2, hkd]

private theorem preimage_ofInfPath_singleton_eq_empty' {V : Type*} {W : WeightedDigraph V}
    {x : V} (u : FinPathFrom W x) :
    ofInfPath ⁻¹' ({ofFinPath u} : Set (PathSpace W x)) = ∅ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have hval := congrFun (congrArg Subtype.val h) (u.1.length + 1)
  simp only [ofInfPath_apply, ofFinPath_apply,
    show ¬ (u.1.length + 1 ≤ u.1.length) by omega, ↓reduceDIte] at hval
  exact absurd hval (by simp)

private theorem borelSpace_subtype_of_discrete' {V : Type*} [Countable V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] (S : Set V) : BorelSpace S := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s _
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
  · exact MeasurableSpace.generateFrom_le fun s _ ↦ (Set.to_countable s).measurableSet

end PrivateHelpers

/-! ### 3. Theorem 5.5 (`thr:8`): Convergence of uniform distributions with aperiodicity -/

section UniformAperiodic

variable {V : Type*}

/-- Cylinder probability convergence for uniform distributions when `ρ(W) > 0`, all vertices are
accessible from `x₀`, and every basic class is aperiodic (Theorem 5.5). -/
theorem tendsto_uniformMeasure_upCylinder_of_aperiodic [Fintype V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {x₀ : V}
    (hacc : ∀ y : V, W.HasAccess x₀ y)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D)
    (u : FinPathFrom W x₀) :
    Tendsto (fun k : ℕ ↦ (W.uniformMeasure x₀ k).real (UpCylinder u)) atTop
      (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        (W.boltzmannLimitVec u.1.final / W.boltzmannLimitVec x₀))) := by
  have hγ : W.gamma x₀ = W.spectralRadius := gamma_eq_spectralRadius_of_forall_hasAccess hacc
  have hγ_pos : 0 < W.gamma x₀ := hγ.symm ▸ hρ
  have hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀ :=
    (mem_spannedUmbrellaVertices_of_forall_hasAccess hρ hacc x₀).2
  have hx₀_pos : 0 < W.boltzmannLimitVec x₀ :=
    (boltzmannLimitVec_pos_iff hρ hacc x₀).mpr hx₀
  let h : ℕ := W.residualOrder
  have hh_pos : 1 ≤ h := residualOrder_pos hρ
  let c : ℕ → ℝ := fun n ↦ (Nat.choose n (h - 1) : ℝ) * W.spectralRadius ^ n
  have hmat := tendsto_div_choose_pow_adjMatrix_of_aperiodic hρ haper
  have hsum_lim : ∀ z : V,
      Tendsto (fun n : ℕ ↦ (c n)⁻¹ * pathWeightSumFrom W z n) atTop
        (𝓝 (W.boltzmannLimitVec z)) := fun z ↦ by
    have hrow : Tendsto
        (fun n : ℕ ↦ ∑ y : V, ((c n)⁻¹ • (W.adjMatrix ^ n)) z y) atTop
        (𝓝 (∑ y : V, W.residualMatrix z y)) :=
      tendsto_finsetSum Finset.univ fun y _ ↦
        (continuous_id.matrix_elem z y).continuousAt.tendsto.comp hmat
    rw [← boltzmannLimitVec_apply] at hrow
    refine hrow.congr fun n ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, pathWeightSumFrom_eq_sum_pow]
  have hnum_lim :
      Tendsto (fun k : ℕ ↦ (c (k - u.1.length))⁻¹ * pathWeightSumFrom W u.1.final (k - u.1.length))
        atTop (𝓝 (W.boltzmannLimitVec u.1.final)) :=
    (hsum_lim u.1.final).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + u.1.length, fun k hk ↦ by omega⟩)
  have hden_lim : Tendsto (fun k : ℕ ↦ (c k)⁻¹ * pathWeightSumFrom W x₀ k) atTop
      (𝓝 (W.boltzmannLimitVec x₀)) := hsum_lim x₀
  have hfac_lim : Tendsto (fun k : ℕ ↦ c (k - u.1.length) / c k) atTop
      (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)))) := by
    have hch := (tendsto_choose_sub_div_choose u.1.length (h - 1)).mul_const
      (W.spectralRadius ^ (-(u.1.length : ℤ)))
    rw [one_mul] at hch
    refine hch.congr' ?_
    filter_upwards [eventually_ge_atTop u.1.length] with k hk
    have hpow : W.spectralRadius ^ (k - u.1.length) / W.spectralRadius ^ k =
        W.spectralRadius ^ (-(u.1.length : ℤ)) := by
      calc W.spectralRadius ^ (k - u.1.length) / W.spectralRadius ^ k
          = W.spectralRadius ^ ((k - u.1.length : ℕ) : ℤ) /
              W.spectralRadius ^ ((k : ℕ) : ℤ) := by simp
        _ = W.spectralRadius ^ (((k - u.1.length : ℕ) : ℤ) - (k : ℕ)) :=
              (zpow_sub₀ hρ.ne' _ _).symm
        _ = W.spectralRadius ^ (-(u.1.length : ℤ)) := by
              congr 1; omega
    dsimp only [c]
    rw [mul_div_mul_comm, hpow]
  have hlim : Tendsto (fun k : ℕ ↦ u.1.pathWeight *
      (((c (k - u.1.length))⁻¹ * pathWeightSumFrom W u.1.final (k - u.1.length)) /
        ((c k)⁻¹ * pathWeightSumFrom W x₀ k) * (c (k - u.1.length) / c k))) atTop
      (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        (W.boltzmannLimitVec u.1.final / W.boltzmannLimitVec x₀))) := by
    have hq := (tendsto_const_nhds (x := u.1.pathWeight)).mul
      ((hnum_lim.div hden_lim hx₀_pos.ne').mul hfac_lim)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hq
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (u.1.length + (h - 1))] with k hk
  have hk_len : u.1.length ≤ k := by omega
  have hck_ne : c k ≠ 0 := mul_ne_zero
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : h - 1 ≤ k))).ne'
    (pow_ne_zero k hρ.ne')
  have hckl_ne : c (k - u.1.length) ≠ 0 := mul_ne_zero
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : h - 1 ≤ k - u.1.length))).ne'
    (pow_ne_zero _ hρ.ne')
  rw [uniformMeasure_upCylinder W x₀ hγ_pos u hk_len]
  field_simp [hck_ne, hckl_ne]

/-- **Theorem 5.5 (`thr:8`)**: when `ρ(W) > 0`, all vertices are accessible from `x₀`, and all
basic classes of `W` are aperiodic, `uniformProbMeasure x₀ k` converges weakly as `k → ∞` to the
same limit cocycle measure on `W.spannedUmbrella x₀` as the Boltzmann distributions in Theorem 5.2.
-/
theorem tendsto_uniformMeasure_of_aperiodic [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {x₀ : V} (hacc : ∀ y : V, W.HasAccess x₀ y)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D) :
    let hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀ :=
      (mem_spannedUmbrellaVertices_of_forall_hasAccess hρ hacc x₀).2
    Tendsto (W.uniformProbMeasure x₀) atTop
      (𝓝 ((W.boltzmannLimitCocycleMeasure hρ x₀ hacc ⟨x₀, hx₀⟩).map
        (ofInfPath ∘ spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩))) := by
  intro hx₀
  have hγ : W.gamma x₀ = W.spectralRadius := gamma_eq_spectralRadius_of_forall_hasAccess hacc
  have hγ_pos : 0 < W.gamma x₀ := hγ.symm ▸ hρ
  let f : InfPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀⟩ → PathSpace W x₀ :=
    ofInfPath ∘ spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩
  have hf_meas : Measurable f :=
    measurable_ofInfPath.comp (measurable_spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩)
  let ν : ProbabilityMeasure (PathSpace W x₀) :=
    (W.boltzmannLimitCocycleMeasure hρ x₀ hacc ⟨x₀, hx₀⟩).map f
  have hnb : (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo (inv_pos.mpr hρ).ne]; exact Set.right_mem_Icc.mpr (inv_pos.mpr hρ).le)
  have hb_cyl := (tendsto_probabilityMeasure_pathSpace_iff.mp
    (tendsto_boltzmannMeasure_of_accessible hρ hacc)).1
  rw [tendsto_probabilityMeasure_pathSpace_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · have hb_u := hb_cyl u
    have hb_u' : Tendsto (fun s : ℝ ↦ (W.boltzmannMeasure x₀ s).real (UpCylinder u))
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
        (𝓝 ((ν : Measure (PathSpace W x₀)).real (UpCylinder u))) := by
      refine hb_u.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_lt : s * W.gamma x₀ < 1 := by
        rw [hγ]
        have h := mul_lt_mul_of_pos_right hs.2 hρ
        rwa [inv_mul_cancel₀ hρ.ne'] at h
      exact congrArg (fun m : Measure (PathSpace W x₀) ↦ m.real (UpCylinder u))
        (coe_boltzmannProbMeasure W x₀ hs.1.le hs_lt)
    have hν_eq : (ν : Measure (PathSpace W x₀)).real (UpCylinder u) =
        W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
          (W.boltzmannLimitVec u.1.final / W.boltzmannLimitVec x₀) :=
      tendsto_nhds_unique hb_u' (tendsto_boltzmannMeasure_upCylinder hρ hacc u)
    rw [hν_eq]
    refine (tendsto_uniformMeasure_upCylinder_of_aperiodic hρ hacc haper u).congr fun k ↦ ?_
    rw [coe_uniformProbMeasure W x₀ hγ_pos k]
  · have hν_sing : (ν : Measure (PathSpace W x₀)).real {ofFinPath u} = 0 := by
      rw [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply hf_meas (isClopen_singleton_ofFinPath u).isClosed.measurableSet]
      change (W.boltzmannLimitCocycleMeasure hρ x₀ hacc ⟨x₀, hx₀⟩ :
          Measure (InfPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀⟩)).real
            (spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩ ⁻¹'
              (ofInfPath ⁻¹' ({ofFinPath u} : Set (PathSpace W x₀)))) = 0
      rw [preimage_ofInfPath_singleton_eq_empty' u, Set.preimage_empty, measureReal_empty]
    rw [hν_sing]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop u.1.length] with k hk
    rw [coe_uniformProbMeasure W x₀ hγ_pos k, uniformMeasure_singleton_eq_zero_of_lt W x₀ hk]

end UniformAperiodic

/-! ### 4. Theorem 5.6 (`thr:9`): Uniform distributions for strongly connected digraphs -/

section StronglyConnectedUniform

variable {V : Type*}

/-- In a strongly connected weighted digraph of positive spectral radius, `U(x₀) = V` for every
vertex `x₀` (Theorem 5.6). -/
theorem spannedUmbrellaVertices_eq_univ_of_isStronglyConnected [Fintype V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius)
    (x₀ : V) : W.spannedUmbrellaVertices x₀ = Set.univ := by
  classical
  have _ : Nonempty V := ⟨x₀⟩
  have hF_ne : W.adjMatrix ≠ 0 := (adjMatrix_ne_zero_of_pos_spectralRadius hρ).2
  have hW : W.IsUmbrella := IsStronglyConnected.isUmbrella hconn hF_ne
  have hB : W.IsBasicClass Set.univ :=
    (isBasicClass_iff_eq_univ_of_isStronglyConnected hconn Set.univ).mpr rfl
  have hacc : ∀ y : V, W.HasAccess x₀ y := (W.isStronglyConnected_def).mp hconn x₀
  ext y
  simp only [Set.mem_univ, iff_true]
  rw [(mem_spannedUmbrellaVertices_of_forall_hasAccess hρ hacc y).1]
  simp only [Matrix.mulVec, dotProduct, mul_one]
  have hyy : 0 < W.residualMatrix y y :=
    (umbrella_residualMatrix_pos_iff hW y y).mpr
      ⟨W.hasAccess_refl y, Set.univ, hB, Set.mem_univ y⟩
  exact lt_of_lt_of_le hyy (Finset.single_le_sum
    (fun z _ ↦ W.residualMatrix_nonneg hρ y z) (Finset.mem_univ y))

private theorem pathWeightSumBetween_pos_of_finPath [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {x y : V} (u : FinPathBetween W x y) :
    0 < (W.adjMatrix ^ u.1.length) x y := by
  classical
  rw [← pathWeightSumBetween_eq_pow_adjMatrix]
  let _ : Fintype (FinPathBetweenLen W x y u.1.length) :=
    Fintype.ofEquiv _ (finPathBetweenLenEquiv W x y u.1.length).symm
  rw [pathWeightSumBetween_def, tsum_fintype]
  exact lt_of_lt_of_le u.1.pathWeight_pos
    (Finset.single_le_sum (fun v _ ↦ v.1.pathWeight_nonneg)
      (Finset.mem_univ (⟨u.1, u.2.1, u.2.2, rfl⟩ : FinPathBetweenLen W x y u.1.length)))

private theorem periodicClass_shift_of_pow_pos [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) {x y : V} {L i s : ℕ}
    (hL : 0 < (A ^ L) x y) (hmod : (L + s) % A.matrixPeriod = i % A.matrixPeriod) :
    periodicClass A y s = periodicClass A x i := by
  have _ : Nonempty V := ⟨x⟩
  set d := A.matrixPeriod
  have hd_pos : 0 < d := Matrix.one_le_matrixPeriod_of_isIrreducible hA
  ext z
  rw [mem_periodicClass_iff_exists_pow_pos hA y z s, mem_periodicClass_iff_exists_pow_pos hA x z i]
  constructor
  · rintro ⟨m, hm, hm_mod⟩
    refine ⟨L + m, pow_apply_add_pos_of_pos hA.nonneg hL hm, ?_⟩
    rw [Nat.add_mod, hm_mod, ← Nat.add_mod, hmod]
  · rintro ⟨m, hm, hm_mod⟩
    obtain ⟨b, _, hb_pos⟩ := hA.hasAccess y x
    refine ⟨b + m, pow_apply_add_pos_of_pos hA.nonneg hb_pos hm, ?_⟩
    have hdvd : d ∣ L + b := by
      dsimp only [d]
      rw [Matrix.matrixPeriod_eq_statePeriod hA x]
      exact Matrix.statePeriod_dvd_of_pow_pos (by omega : 1 ≤ L + b)
        (pow_apply_add_pos_of_pos hA.nonneg hL hb_pos)
    have h1 : ((L + b : ℕ) : ℤ) ≡ 0 [ZMOD (d : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdvd)
    have h2 : ((L + s : ℕ) : ℤ) ≡ (i : ℤ) [ZMOD (d : ℤ)] := by
      change ((L + s : ℕ) : ℤ) % (d : ℤ) = (i : ℤ) % (d : ℤ)
      exact_mod_cast hmod
    have h3 : (m : ℤ) ≡ (i : ℤ) [ZMOD (d : ℤ)] := by
      change (m : ℤ) % (d : ℤ) = (i : ℤ) % (d : ℤ)
      exact_mod_cast hm_mod
    have hdiff : ((b + m : ℕ) : ℤ) + ((L + s : ℕ) : ℤ) ≡ (s : ℤ) + (i : ℤ) + 0
        [ZMOD (d : ℤ)] := by
      rw [show ((b + m : ℕ) : ℤ) + ((L + s : ℕ) : ℤ) = (s : ℤ) + (m : ℤ) + ((L + b : ℕ) : ℤ)
        by push_cast; ring]
      exact (h3.add_left (s : ℤ)).add h1
    have hsub : ((b + m : ℕ) : ℤ) ≡ (s : ℤ) [ZMOD (d : ℤ)] := by
      simpa using hdiff.sub h2
    exact_mod_cast hsub

private theorem tendsto_inv_pow_mul_pathWeightSumFrom_mod [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius)
    {u₀ v₀ : V → ℝ} (hu₀ : ∀ x, 0 < u₀ x) (hv₀ : ∀ x, 0 < v₀ x)
    (hAu₀ : W.adjMatrix *ᵥ u₀ = W.spectralRadius • u₀)
    (hv₀A : v₀ ᵥ* W.adjMatrix = W.spectralRadius • v₀) (hv₀u₀ : v₀ ⬝ᵥ u₀ = 1)
    (z : V) (s : ℕ) :
    Tendsto
      (fun q : ℕ ↦
        W.spectralRadius⁻¹ ^ (q * W.adjMatrix.matrixPeriod + s) *
          pathWeightSumFrom W z (q * W.adjMatrix.matrixPeriod + s))
      atTop
      (𝓝 ((W.adjMatrix.matrixPeriod : ℝ) * u₀ z *
        ∑ y : V, (periodicClass W.adjMatrix z s).indicator v₀ y)) := by
  classical
  have _ : Nonempty V := ⟨z⟩
  have hirr : W.adjMatrix.IsIrreducible :=
    isIrreducible_of_isStronglyConnected_of_pos_spectralRadius hconn hρ
  set d := W.adjMatrix.matrixPeriod
  have hterm : ∀ y : V,
      Tendsto
        (fun q : ℕ ↦
          W.spectralRadius⁻¹ ^ (q * d + s) * (W.adjMatrix ^ (q * d + s)) z y)
        atTop
        (𝓝 (if y ∈ periodicClass W.adjMatrix z s then (d : ℝ) * u₀ z * v₀ y else 0)) := by
    intro y
    by_cases hy : y ∈ periodicClass W.adjMatrix z s
    · simp only [hy, ↓reduceIte]
      have hmod : (s : ℤ) ≡ (Matrix.firstPassageTime W.adjMatrix z y : ℤ) [ZMOD (d : ℤ)] := by
        change (s : ℤ) % (d : ℤ) = (Matrix.firstPassageTime W.adjMatrix z y : ℤ) % (d : ℤ)
        exact_mod_cast ((mem_periodicClass_iff W.adjMatrix z y s).mp hy).symm
      have hpos : ∃ q₀ : ℕ, 0 < (W.adjMatrix ^ (q₀ * d + s)) z y :=
        (Matrix.exists_pow_cyclic_pos_iff_modEq hirr z y s).mpr hmod
      exact Matrix.tendsto_pow_cyclic_of_isIrreducible hirr hρ hu₀ hv₀ hAu₀ hv₀A hv₀u₀ z y s hpos
    · simp only [hy, ↓reduceIte]
      have hnot : ¬ ((s : ℤ) ≡ (Matrix.firstPassageTime W.adjMatrix z y : ℤ) [ZMOD (d : ℤ)]) :=
        fun hmod ↦ hy ((mem_periodicClass_iff W.adjMatrix z y s).mpr
          (by exact_mod_cast hmod.symm))
      refine tendsto_const_nhds.congr fun q ↦ ?_
      rw [Matrix.pow_cyclic_eq_zero_of_not_modEq hirr z y s hnot q, mul_zero]
  have hsum := tendsto_finsetSum (Finset.univ : Finset V) fun y _ ↦ hterm y
  have hrhs :
      (∑ y : V, if y ∈ periodicClass W.adjMatrix z s then (d : ℝ) * u₀ z * v₀ y else 0) =
        (d : ℝ) * u₀ z * ∑ y : V, (periodicClass W.adjMatrix z s).indicator v₀ y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ periodicClass W.adjMatrix z s <;> simp [hy]
  rw [hrhs] at hsum
  refine hsum.congr fun q ↦ ?_
  rw [pathWeightSumFrom_eq_sum_pow, Finset.mul_sum]

/-- Cylinder probability convergence for uniform distributions on strongly connected digraphs of
positive spectral radius (Theorem 5.6). -/
theorem tendsto_uniformMeasure_upCylinder_of_isStronglyConnected [Fintype V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius)
    {r : V → ℝ} (hr_pos : ∀ x : V, 0 < r x)
    (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r)
    (x₀ : V) (u : FinPathFrom W x₀) :
    Tendsto (fun k : ℕ ↦ (W.uniformMeasure x₀ k).real (UpCylinder u)) atTop
      (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight * (r u.1.final / r x₀))) := by
  classical
  have _ : Nonempty V := ⟨x₀⟩
  have hirr : W.adjMatrix.IsIrreducible :=
    isIrreducible_of_isStronglyConnected_of_pos_spectralRadius hconn hρ
  have hacc : ∀ y : V, W.HasAccess x₀ y := (W.isStronglyConnected_def).mp hconn x₀
  have hγ : W.gamma x₀ = W.spectralRadius := gamma_eq_spectralRadius_of_forall_hasAccess hacc
  have hγ_pos : 0 < W.gamma x₀ := hγ.symm ▸ hρ
  obtain ⟨ρ₀, u₀, v₀, hρ₀, hu₀, hv₀, hAu₀, hv₀A, hv₀u₀⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hirr
  have hρ₀_eq : ρ₀ = W.spectralRadius := by
    have h1 := Matrix.spectralRadius_eq_perronRoot hirr hu₀ hAu₀
    have h2 := Matrix.spectralRadius_eq_perronRoot hirr hr_pos hr_eig
    exact (ENNReal.ofReal_eq_ofReal_iff hρ₀.le hρ.le).mp (h1.symm.trans h2)
  subst hρ₀_eq
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hu₀ hAu₀ hr_eig
  have hratio : r u.1.final / r x₀ = u₀ u.1.final / u₀ x₀ := by
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h0 : r x₀ = 0 := by simpa [hc0] using congrFun hc x₀
      exact (hr_pos x₀).ne' h0
    have hf : r u.1.final = c * u₀ u.1.final := congrFun hc u.1.final
    have hx : r x₀ = c * u₀ x₀ := congrFun hc x₀
    rw [hf, hx, mul_div_mul_left _ _ hc_ne]
  rw [hratio]
  set d := W.adjMatrix.matrixPeriod
  have hd_pos : 0 < d := Matrix.one_le_matrixPeriod_of_isIrreducible hirr
  refine tendsto_atTop_of_mod_subseq hd_pos fun i ↦ ?_
  let K₀ : ℕ := u.1.length / d + 1
  have hK₀_gt : u.1.length < K₀ * d := by
    have h := Nat.lt_mul_div_succ u.1.length hd_pos
    simpa [K₀, mul_comm] using h
  refine tendsto_shift_add_atTop K₀ ?_
  let s : ℕ := K₀ * d + i.1 - u.1.length
  have hs_mod : (u.1.length + s) % d = i.1 % d := by
    have heq : u.1.length + s = K₀ * d + i.1 := by omega
    rw [heq, Nat.mul_add_mod_self_right]
  have hL_pos : 0 < (W.adjMatrix ^ u.1.length) x₀ u.1.final :=
    pathWeightSumBetween_pos_of_finPath ⟨u.1, u.2, rfl⟩
  have hper_eq : periodicClass W.adjMatrix u.1.final s = periodicClass W.adjMatrix x₀ i.1 :=
    periodicClass_shift_of_pow_pos hirr hL_pos hs_mod
  let S_i : ℝ := ∑ y : V, (periodicClass W.adjMatrix x₀ i.1).indicator v₀ y
  have hSi_pos : 0 < S_i := by
    obtain ⟨y₀, hy₀⟩ := periodicClass_nonempty hirr x₀ i.1
    have hnn : ∀ y : V, 0 ≤ (periodicClass W.adjMatrix x₀ i.1).indicator v₀ y := fun y ↦
      Set.indicator_nonneg (fun y _ ↦ (hv₀ y).le) y
    have hy₀_pos : 0 < (periodicClass W.adjMatrix x₀ i.1).indicator v₀ y₀ := by
      simpa [Set.indicator_of_mem hy₀] using hv₀ y₀
    exact lt_of_lt_of_le hy₀_pos (Finset.single_le_sum (fun y _ ↦ hnn y) (Finset.mem_univ y₀))
  have hden_pos : 0 < (d : ℝ) * u₀ x₀ * S_i :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hd_pos) (hu₀ x₀)) hSi_pos
  have hnum_lim := tendsto_inv_pow_mul_pathWeightSumFrom_mod hconn hρ hu₀ hv₀ hAu₀ hv₀A hv₀u₀
    u.1.final s
  have hden_lim := tendsto_inv_pow_mul_pathWeightSumFrom_mod hconn hρ hu₀ hv₀ hAu₀ hv₀A hv₀u₀
    x₀ (K₀ * d + i.1)
  have hper_mod :
      periodicClass W.adjMatrix x₀ (K₀ * d + i.1) = periodicClass W.adjMatrix x₀ i.1 := by
    ext y
    rw [mem_periodicClass_iff, mem_periodicClass_iff]
    dsimp only [d]
    rw [Nat.mul_add_mod_self_right]
  rw [hper_eq] at hnum_lim
  rw [hper_mod] at hden_lim
  have hq :
      Tendsto
        (fun m : ℕ ↦
          W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
            ((W.spectralRadius⁻¹ ^ (m * d + s) * pathWeightSumFrom W u.1.final (m * d + s)) /
              (W.spectralRadius⁻¹ ^ (m * d + (K₀ * d + i.1)) *
                pathWeightSumFrom W x₀ (m * d + (K₀ * d + i.1)))))
        atTop
        (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
          (((d : ℝ) * u₀ u.1.final * S_i) / ((d : ℝ) * u₀ x₀ * S_i)))) :=
    tendsto_const_nhds.mul (hnum_lim.div hden_lim hden_pos.ne')
  have hlim_eq :
      ((d : ℝ) * u₀ u.1.final * S_i) / ((d : ℝ) * u₀ x₀ * S_i) = u₀ u.1.final / u₀ x₀ := by
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
    have hS_ne : S_i ≠ 0 := hSi_pos.ne'
    field_simp [hd_ne, hS_ne, (hu₀ x₀).ne']
  rw [hlim_eq] at hq
  refine hq.congr fun m ↦ ?_
  have hk_eq : (m + K₀) * d + i.1 = m * d + (K₀ * d + i.1) := by ring
  have hk_ge : u.1.length ≤ (m + K₀) * d + i.1 := by nlinarith
  have hk_sub : (m + K₀) * d + i.1 - u.1.length = m * d + s := by omega
  rw [uniformMeasure_upCylinder W x₀ hγ_pos u hk_ge, hk_sub, hk_eq]
  have hpow_ratio :
      W.spectralRadius ^ (-(u.1.length : ℤ)) *
          (W.spectralRadius⁻¹ ^ (m * d + s) / W.spectralRadius⁻¹ ^ (m * d + (K₀ * d + i.1))) =
        1 := by
    have heq_exp : m * d + (K₀ * d + i.1) = (m * d + s) + u.1.length := by omega
    rw [heq_exp]
    rw [pow_add W.spectralRadius⁻¹ (m * d + s) u.1.length, ← div_div,
      div_self (pow_ne_zero _ (inv_ne_zero hρ.ne')), one_div, inv_pow, inv_inv, _root_.zpow_neg,
      zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hρ.ne')]
  calc W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        ((W.spectralRadius⁻¹ ^ (m * d + s) * pathWeightSumFrom W u.1.final (m * d + s)) /
          (W.spectralRadius⁻¹ ^ (m * d + (K₀ * d + i.1)) *
            pathWeightSumFrom W x₀ (m * d + (K₀ * d + i.1))))
      = (W.spectralRadius ^ (-(u.1.length : ℤ)) *
          (W.spectralRadius⁻¹ ^ (m * d + s) / W.spectralRadius⁻¹ ^ (m * d + (K₀ * d + i.1)))) *
          (u.1.pathWeight *
            (pathWeightSumFrom W u.1.final (m * d + s) /
              pathWeightSumFrom W x₀ (m * d + (K₀ * d + i.1)))) := by ring
    _ = u.1.pathWeight *
          (pathWeightSumFrom W u.1.final (m * d + s) /
            pathWeightSumFrom W x₀ (m * d + (K₀ * d + i.1))) := by rw [hpow_ratio, one_mul]

/-- **Theorem 5.6 (`thr:9`)**: for a strongly connected weighted digraph `W` of positive spectral
radius and any positive right Perron eigenvector `r` of `W.adjMatrix`, `uniformProbMeasure x₀ k`
converges weakly as `k → ∞` to the pushforward of `completeCocycleMeasureOfEigenvector hρ r`. -/
theorem tendsto_uniformMeasure_of_isStronglyConnected [Fintype V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius) {r : V → ℝ}
    (hr_pos : ∀ x : V, 0 < r x) (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) (x₀ : V) :
    Tendsto (W.uniformProbMeasure x₀) atTop
      (𝓝 ((W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig x₀).map ofInfPath)) := by
  have hγ : W.gamma x₀ = W.spectralRadius :=
    gamma_eq_spectralRadius_of_forall_hasAccess ((W.isStronglyConnected_def).mp hconn x₀)
  have hγ_pos : 0 < W.gamma x₀ := hγ.symm ▸ hρ
  let ν : ProbabilityMeasure (PathSpace W x₀) :=
    (W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig x₀).map ofInfPath
  rw [tendsto_probabilityMeasure_pathSpace_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · have hν_eq : (ν : Measure (PathSpace W x₀)).real (UpCylinder u) =
        W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight * (r u.1.final / r x₀) := by
      rw [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply measurable_ofInfPath (measurableSet_upCylinder u),
        preimage_ofInfPath_upCylinder u, completeCocycleMeasureOfEigenvector_upInfCylinder]
    rw [hν_eq]
    refine (tendsto_uniformMeasure_upCylinder_of_isStronglyConnected hconn hρ hr_pos hr_eig x₀
      u).congr fun k ↦ ?_
    rw [coe_uniformProbMeasure W x₀ hγ_pos k]
  · have hν_sing : (ν : Measure (PathSpace W x₀)).real {ofFinPath u} = 0 := by
      rw [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply measurable_ofInfPath
          (isClopen_singleton_ofFinPath u).isClosed.measurableSet,
        preimage_ofInfPath_singleton_eq_empty' u, measureReal_empty]
    rw [hν_sing]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop u.1.length] with k hk
    rw [coe_uniformProbMeasure W x₀ hγ_pos k, uniformMeasure_singleton_eq_zero_of_lt W x₀ hk]

/-- **Theorem 5.6 (`thr:9`, intrinsic form)**: `uniformProbMeasure x₀ k` converges weakly to the
pushforward of the unique complete cocycle measure `μ` on a strongly connected digraph `W`. -/
theorem tendsto_uniformMeasure_completeCocycle_of_isStronglyConnected [Fintype V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius)
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)}
    (hμ : W.IsCompleteCocycleMeasure μ) (x₀ : V) :
    Tendsto (W.uniformProbMeasure x₀) atTop (𝓝 ((μ x₀).map ofInfPath)) := by
  classical
  have _ : Nonempty V := ⟨x₀⟩
  have hirr : W.adjMatrix.IsIrreducible :=
    isIrreducible_of_isStronglyConnected_of_pos_spectralRadius hconn hρ
  obtain ⟨ρ₀, r, _, hρ₀, hr_pos, _, hAr, _, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hirr
  have hρ₀_eq : ρ₀ = W.spectralRadius := by
    have h1 := Matrix.spectralRadius_eq_perronRoot hirr hr_pos hAr
    have h2 : _root_.spectralRadius ℂ (W.adjMatrix.map Complex.ofReal) =
        ENNReal.ofReal W.spectralRadius := by
      rw [W.spectralRadius_def, Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
    exact (ENNReal.ofReal_eq_ofReal_iff hρ₀.le hρ.le).mp (h1.symm.trans h2)
  rw [hρ₀_eq] at hAr
  have hμ_eq :=
    ((existsUnique_completeCocycleMeasure_of_isStronglyConnected hconn hρ).2 μ hμ r hr_pos hAr).1
  rw [hμ_eq]
  exact tendsto_uniformMeasure_of_isStronglyConnected hconn hρ hr_pos hAr x₀

end StronglyConnectedUniform

/-! ### 5. Theorem 5.7 (`thr:10`, repaired): Uniform distributions on umbrella digraphs -/

section UmbrellaUniform

variable {V : Type*}

/-- Normalized periodic weight `β_{x, i} = ρ^{-i} (Π_d F^i 1)_x` for a common multiple `d` of
the basic-class periods of `W` (`Π_d = (W.powDigraph d).residualMatrix`, Theorem 5.7). -/
noncomputable def umbrellaBeta [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (d : ℕ) (x : V) (i : ℕ) : ℝ :=
  W.spectralRadius ^ (-(i : ℤ)) *
    ((W.powDigraph d).residualMatrix *ᵥ (W.adjMatrix ^ i *ᵥ (fun _ ↦ 1))) x

theorem umbrellaBeta_def [Fintype V] [DecidableEq V] (W : WeightedDigraph V) (d : ℕ) :
    W.umbrellaBeta d = fun (x : V) (i : ℕ) ↦
      W.spectralRadius ^ (-(i : ℤ)) *
        ((W.powDigraph d).residualMatrix *ᵥ (W.adjMatrix ^ i *ᵥ (fun _ ↦ 1))) x := by rfl

@[simp]
theorem umbrellaBeta_apply [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (d : ℕ) (x : V) (i : ℕ) :
    W.umbrellaBeta d x i =
      W.spectralRadius ^ (-(i : ℤ)) *
        ((W.powDigraph d).residualMatrix *ᵥ (W.adjMatrix ^ i *ᵥ (fun _ ↦ 1))) x := by rfl

theorem umbrellaBeta_add_period [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {d : ℕ} (hd : 0 < d) (x : V) (i : ℕ) :
    W.umbrellaBeta d x (i + d) = W.umbrellaBeta d x i := by
  have hWd_sr : (W.powDigraph d).spectralRadius = W.spectralRadius ^ d :=
    powDigraph_spectralRadius W hd
  have hWd_ρ : 0 < (W.powDigraph d).spectralRadius := hWd_sr ▸ pow_pos hρ d
  have heig : (W.powDigraph d).residualMatrix * W.adjMatrix ^ d =
      W.spectralRadius ^ d • (W.powDigraph d).residualMatrix := by
    have h := (W.powDigraph d).residualMatrix_mul_adjMatrix hWd_ρ
    simpa [powDigraph_adjMatrix, hWd_sr] using h
  have hvec :
      ((W.powDigraph d).residualMatrix *ᵥ (W.adjMatrix ^ (i + d) *ᵥ (fun _ ↦ 1))) x =
        W.spectralRadius ^ d *
          ((W.powDigraph d).residualMatrix *ᵥ (W.adjMatrix ^ i *ᵥ (fun _ ↦ 1))) x := by
    rw [add_comm i d, pow_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, heig,
      smul_mul_assoc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply,
      smul_eq_mul]
  rw [umbrellaBeta_apply, umbrellaBeta_apply, hvec, ← mul_assoc]
  congr 1
  rw [show (-((i + d : ℕ) : ℤ)) = -(i : ℤ) - (d : ℤ) by push_cast; ring,
    zpow_sub₀ hρ.ne', zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero d hρ.ne')]

theorem umbrellaBeta_add_mul_period [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {d : ℕ} (hd : 0 < d) (x : V) (i q : ℕ) :
    W.umbrellaBeta d x (i + q * d) = W.umbrellaBeta d x i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.add_mul, one_mul, ← add_assoc, umbrellaBeta_add_period hρ hd, ih]

theorem umbrellaBeta_mod [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {d : ℕ} (hd : 0 < d) (x : V) (i : ℕ) :
    W.umbrellaBeta d x (i % d) = W.umbrellaBeta d x i := by
  have hdiv : i % d + (i / d) * d = i := by
    rw [mul_comm]
    exact Nat.mod_add_div i d
  conv_rhs => rw [← hdiv]
  exact (umbrellaBeta_add_mul_period hρ hd x (i % d) (i / d)).symm

/-- For an umbrella digraph `W` and common multiple `d > 0` of its basic-class periods,
`0 < W.umbrellaBeta d x i` for every vertex `x` and index `i : ℕ`. -/
theorem umbrellaBeta_pos [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    (x : V) (i : ℕ) :
    0 < W.umbrellaBeta d x i := by
  have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
  have hWd_umb : (W.powDigraph d).IsUmbrella := powDigraph_isUmbrella hW hd hd_dvd
  have hWd_sr : (W.powDigraph d).spectralRadius = W.spectralRadius ^ d :=
    powDigraph_spectralRadius W hd
  have hWd_ρ : 0 < (W.powDigraph d).spectralRadius := hWd_sr ▸ pow_pos hρ d
  obtain ⟨C, hC_fin, b, hbC, hxb⟩ := exists_basicClass_hasAccess_of_isUmbrella hWd_umb x
  have hC : (W.powDigraph d).IsBasicClass C :=
    ((W.powDigraph d).mem_basicClassFinset_iff C).mp hC_fin
  have hxb_pos : 0 < (W.powDigraph d).residualMatrix x b :=
    (umbrella_residualMatrix_pos_iff hWd_umb x b).mpr ⟨hxb, C, hC, hbC⟩
  have hγb : W.gamma b = W.spectralRadius := gamma_eq_spectralRadius_of_isUmbrella hW b
  have hZb_pos : 0 < pathWeightSumFrom W b i :=
    pathWeightSumFrom_pos_of_gamma_pos W b (hγb.symm ▸ hρ) i
  rw [umbrellaBeta_apply]
  refine mul_pos (zpow_pos hρ _) ?_
  simp only [Matrix.mulVec, dotProduct, mul_one]
  have hterm : ∀ y : V,
      0 ≤ (W.powDigraph d).residualMatrix x y * ∑ z : V, (W.adjMatrix ^ i) y z := fun y ↦
    mul_nonneg ((W.powDigraph d).residualMatrix_nonneg hWd_ρ x y)
      (Finset.sum_nonneg fun z _ ↦ pow_apply_nonneg W.adjMatrix_nonneg i y z)
  have hb_term : 0 < (W.powDigraph d).residualMatrix x b * ∑ z : V, (W.adjMatrix ^ i) b z := by
    rw [← pathWeightSumFrom_eq_sum_pow]
    exact mul_pos hxb_pos hZb_pos
  exact lt_of_lt_of_le hb_term (Finset.single_le_sum (fun y _ ↦ hterm y) (Finset.mem_univ b))

private theorem natMod_sub_of_add_period {d i l K₀ : ℕ} (hle : l ≤ K₀ * d + i) :
    (K₀ * d + i - l) % d = Int.natMod ((i : ℤ) - (l : ℤ)) d := by
  have hcast : (((K₀ * d + i - l : ℕ) % d : ℕ) : ℤ) = ((i : ℤ) - (l : ℤ)) % (d : ℤ) := by
    have hsub : ((K₀ * d + i - l : ℕ) : ℤ) = (i : ℤ) - (l : ℤ) + (d : ℤ) * (K₀ : ℤ) := by
      push_cast [Nat.cast_sub hle]
      ring
    rw [Int.natCast_mod, hsub, Int.add_mul_emod_self_left]
  have htoNat := congrArg Int.toNat hcast
  rw [Int.toNat_natCast] at htoNat
  simpa [Int.natMod] using htoNat

private theorem tendsto_zpow_mul_pathWeightSumFrom_mod [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hW : W.IsUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    (z : V) (j : ℕ) :
    Tendsto
      (fun m : ℕ ↦ W.spectralRadius ^ (-((m * d + j : ℕ) : ℤ)) * pathWeightSumFrom W z (m * d + j))
      atTop (𝓝 (W.umbrellaBeta d z j)) := by
  have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
  obtain ⟨hWd_aug, _, hWd_sr, hWd_aper, _⟩ :=
    augmentedUmbrella_power_decomp hW.isAugmentedUmbrella hd hd_dvd
  have hWd_ρ : 0 < (W.powDigraph d).spectralRadius := hWd_sr ▸ pow_pos hρ d
  have hWd_ord : (W.powDigraph d).residualOrder = 1 :=
    augmentedUmbrella_residualOrder_eq_one hWd_aug
  have hmat := tendsto_div_choose_pow_adjMatrix_of_aperiodic hWd_ρ hWd_aper
  simp only [hWd_ord, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, hWd_sr] at hmat
  let v : V → ℝ := W.adjMatrix ^ j *ᵥ (fun _ ↦ 1)
  have hvec :
      Tendsto
        (fun m : ℕ ↦
          W.spectralRadius ^ (-(j : ℤ)) *
            ((((W.spectralRadius ^ d) ^ m)⁻¹ • ((W.powDigraph d).adjMatrix ^ m)) *ᵥ v) z)
        atTop
        (𝓝 (W.spectralRadius ^ (-(j : ℤ)) * ((W.powDigraph d).residualMatrix *ᵥ v) z)) := by
    have hmul :
        Tendsto
          (fun m : ℕ ↦
            ∑ w : V,
              (((W.spectralRadius ^ d) ^ m)⁻¹ • ((W.powDigraph d).adjMatrix ^ m)) z w * v w)
          atTop
          (𝓝 (∑ w : V, (W.powDigraph d).residualMatrix z w * v w)) :=
      tendsto_finsetSum Finset.univ fun w _ ↦
        ((continuous_id.matrix_elem z w).continuousAt.tendsto.comp hmat).mul_const (v w)
    exact tendsto_const_nhds.mul hmul
  rw [← umbrellaBeta_apply] at hvec
  refine hvec.congr fun m ↦ ?_
  have hpow : (W.powDigraph d).adjMatrix ^ m * W.adjMatrix ^ j = W.adjMatrix ^ (m * d + j) := by
    rw [powDigraph_adjMatrix, ← pow_mul, mul_comm d m, pow_add]
  have hrow : (((W.powDigraph d).adjMatrix ^ m) *ᵥ v) z = pathWeightSumFrom W z (m * d + j) := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hpow, pathWeightSumFrom_eq_sum_pow]
    simp [Matrix.mulVec, dotProduct]
  have hzpow :
      W.spectralRadius ^ (-(j : ℤ)) * ((W.spectralRadius ^ d) ^ m)⁻¹ =
        W.spectralRadius ^ (-((m * d + j : ℕ) : ℤ)) := by
    rw [← pow_mul, mul_comm d m, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hρ.ne']
    congr 1
    push_cast
    ring
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hrow, ← mul_assoc, hzpow]

/-- Subsequence convergence of `(W.uniformMeasure x (m * d + i)).real (UpCylinder u)` along each
residue class `i` modulo a common multiple `d` of the basic-class periods of an umbrella digraph
`W`. -/
theorem tendsto_uniformMeasure_subseq [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    (x : V) (i : ℕ) (u : FinPathFrom W x) :
    Tendsto (fun m : ℕ ↦ (W.uniformMeasure x (m * d + i)).real (UpCylinder u)) atTop
      (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        (W.umbrellaBeta d u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) d) /
          W.umbrellaBeta d x (i % d)))) := by
  have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
  have hγ_pos : 0 < W.gamma x := (gamma_eq_spectralRadius_of_isUmbrella hW x).symm ▸ hρ
  let K₀ : ℕ := u.1.length / d + 1
  have hK₀_gt : u.1.length < K₀ * d := by
    have h := Nat.lt_mul_div_succ u.1.length hd
    simpa [K₀, mul_comm] using h
  refine tendsto_shift_add_atTop K₀ ?_
  let s : ℕ := K₀ * d + i - u.1.length
  have hnum_lim := tendsto_zpow_mul_pathWeightSumFrom_mod hW hd hd_dvd u.1.final s
  have hden_lim := tendsto_zpow_mul_pathWeightSumFrom_mod hW hd hd_dvd x (K₀ * d + i)
  have hs_beta :
      W.umbrellaBeta d u.1.final s =
        W.umbrellaBeta d u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) d) := by
    rw [← umbrellaBeta_mod hρ hd u.1.final s,
      natMod_sub_of_add_period (by omega : u.1.length ≤ K₀ * d + i)]
  have hi_beta : W.umbrellaBeta d x (K₀ * d + i) = W.umbrellaBeta d x (i % d) := by
    rw [← umbrellaBeta_mod hρ hd x (K₀ * d + i), Nat.mul_add_mod_self_right,
      umbrellaBeta_mod hρ hd]
  rw [hs_beta] at hnum_lim
  rw [hi_beta] at hden_lim
  have hden_pos : 0 < W.umbrellaBeta d x (i % d) := umbrellaBeta_pos hW hd hd_dvd x (i % d)
  have hq :
      Tendsto
        (fun m : ℕ ↦
          W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
            ((W.spectralRadius ^ (-((m * d + s : ℕ) : ℤ)) *
                pathWeightSumFrom W u.1.final (m * d + s)) /
              (W.spectralRadius ^ (-((m * d + (K₀ * d + i) : ℕ) : ℤ)) *
                pathWeightSumFrom W x (m * d + (K₀ * d + i)))))
        atTop
        (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
          (W.umbrellaBeta d u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) d) /
            W.umbrellaBeta d x (i % d)))) :=
    tendsto_const_nhds.mul (hnum_lim.div hden_lim hden_pos.ne')
  refine hq.congr fun m ↦ ?_
  have hk_eq : (m + K₀) * d + i = m * d + (K₀ * d + i) := by ring
  have hk_ge : u.1.length ≤ (m + K₀) * d + i := by nlinarith
  have hk_sub : (m + K₀) * d + i - u.1.length = m * d + s := by omega
  rw [uniformMeasure_upCylinder W x hγ_pos u hk_ge, hk_sub, hk_eq]
  have hpow_ratio :
      W.spectralRadius ^ (-(u.1.length : ℤ)) *
          (W.spectralRadius ^ (-((m * d + s : ℕ) : ℤ)) /
            W.spectralRadius ^ (-((m * d + (K₀ * d + i) : ℕ) : ℤ))) = 1 := by
    rw [← zpow_sub₀ hρ.ne', ← zpow_add₀ hρ.ne']
    have heq0 : -(u.1.length : ℤ) +
        (-((m * d + s : ℕ) : ℤ) - -((m * d + (K₀ * d + i) : ℕ) : ℤ)) = 0 := by
      have hnat : m * d + (K₀ * d + i) = m * d + s + u.1.length := by omega
      have hint : ((m * d + (K₀ * d + i) : ℕ) : ℤ) =
          ((m * d + s : ℕ) : ℤ) + (u.1.length : ℤ) := by exact_mod_cast hnat
      linarith
    rw [heq0, zpow_zero]
  calc W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        ((W.spectralRadius ^ (-((m * d + s : ℕ) : ℤ)) *
            pathWeightSumFrom W u.1.final (m * d + s)) /
          (W.spectralRadius ^ (-((m * d + (K₀ * d + i) : ℕ) : ℤ)) *
            pathWeightSumFrom W x (m * d + (K₀ * d + i))))
      = (W.spectralRadius ^ (-(u.1.length : ℤ)) *
          (W.spectralRadius ^ (-((m * d + s : ℕ) : ℤ)) /
            W.spectralRadius ^ (-((m * d + (K₀ * d + i) : ℕ) : ℤ)))) *
          (u.1.pathWeight *
            (pathWeightSumFrom W u.1.final (m * d + s) /
              pathWeightSumFrom W x (m * d + (K₀ * d + i)))) := by ring
    _ = u.1.pathWeight *
          (pathWeightSumFrom W u.1.final (m * d + s) /
            pathWeightSumFrom W x (m * d + (K₀ * d + i))) := by rw [hpow_ratio, one_mul]

private theorem tendsto_uniformProbMeasure_infPath_of_tendsto_upCylinder [Fintype V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    (W : WeightedDigraph V) (x : V) (hγ_pos : 0 < W.gamma x) (t : FinPathFrom W x → ℝ)
    (hup : ∀ u : FinPathFrom W x,
      Tendsto (fun k : ℕ ↦ (W.uniformProbMeasure x k : Measure (PathSpace W x)).real
        (UpCylinder u)) atTop (𝓝 (t u))) :
    ∃ μ : ProbabilityMeasure (InfPathFrom W x),
      Tendsto (W.uniformProbMeasure x) atTop (𝓝 (μ.map ofInfPath)) := by
  have hsupp : ∀ (k : ℕ) (u : FinPathFrom W x), u.1.length < k →
      (W.uniformProbMeasure x k : Measure (PathSpace W x)).real {ofFinPath u} = 0 :=
    fun k u hu ↦ by
      rw [coe_uniformProbMeasure W x hγ_pos k, uniformMeasure_singleton_eq_zero_of_lt W x hu]
  obtain ⟨μ, ⟨_, hμ_tend⟩, _⟩ :=
    weakConv_of_tendsto_upFinCylinder (W.uniformProbMeasure x) t hsupp hup
  exact ⟨μ, hμ_tend⟩

private theorem exists_infPath_tendsto_of_beta_eq [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    (x : V)
    (hbeta : ∀ (u : FinPathFrom W x) (i j : ℕ),
      W.umbrellaBeta d u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) d) /
          W.umbrellaBeta d x (i % d) =
        W.umbrellaBeta d u.1.final (Int.natMod ((j : ℤ) - (u.1.length : ℤ)) d) /
          W.umbrellaBeta d x (j % d)) :
    ∃ μ : ProbabilityMeasure (InfPathFrom W x),
      Tendsto (W.uniformProbMeasure x) atTop (𝓝 (μ.map ofInfPath)) := by
  have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
  have hγ_pos : 0 < W.gamma x := (gamma_eq_spectralRadius_of_isUmbrella hW x).symm ▸ hρ
  let t : FinPathFrom W x → ℝ := fun u ↦
    W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
      (W.umbrellaBeta d u.1.final (Int.natMod ((0 : ℤ) - (u.1.length : ℤ)) d) /
        W.umbrellaBeta d x (0 % d))
  have hup : ∀ u : FinPathFrom W x,
      Tendsto (fun k : ℕ ↦ (W.uniformProbMeasure x k : Measure (PathSpace W x)).real
        (UpCylinder u)) atTop (𝓝 (t u)) := fun u ↦ by
    refine tendsto_atTop_of_mod_subseq hd fun i ↦ ?_
    have hsub := tendsto_uniformMeasure_subseq hW hd hd_dvd x i.1 u
    have ht_eq :
        W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
            (W.umbrellaBeta d u.1.final (Int.natMod ((i.1 : ℤ) - (u.1.length : ℤ)) d) /
              W.umbrellaBeta d x (i.1 % d)) = t u := by
      dsimp only [t]
      rw [hbeta u i.1 0, Nat.cast_zero]
    rw [ht_eq] at hsub
    exact hsub.congr fun m ↦ by simp [coe_uniformProbMeasure W x hγ_pos]
  exact tendsto_uniformProbMeasure_infPath_of_tendsto_upCylinder W x hγ_pos t hup

/-- **Theorem 5.7 (`thr:10`, repaired, compact path space)**: for an umbrella digraph `W` and
common multiple `d > 0` of its basic-class periods, `(W.uniformProbMeasure x k)` converges weakly
in `ProbabilityMeasure (PathSpace W x)` if and only if the normalized ratios
`W.umbrellaBeta d u.1.final (Int.natMod ((i : ℤ) - u.1.length) d) / W.umbrellaBeta d x (i % d)`
are independent of `i` for all `u : FinPathFrom W x`. -/
theorem tendsto_uniformMeasure_iff_of_isUmbrella [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    (x : V) :
    (∃ ν : ProbabilityMeasure (PathSpace W x),
      Tendsto (W.uniformProbMeasure x) atTop (𝓝 ν)) ↔
      ∀ (u : FinPathFrom W x) (i j : ℕ),
        W.umbrellaBeta d u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) d) /
            W.umbrellaBeta d x (i % d) =
          W.umbrellaBeta d u.1.final (Int.natMod ((j : ℤ) - (u.1.length : ℤ)) d) /
            W.umbrellaBeta d x (j % d) := by
  have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
  have hγ_pos : 0 < W.gamma x := (gamma_eq_spectralRadius_of_isUmbrella hW x).symm ▸ hρ
  constructor
  · rintro ⟨ν, hν⟩ u i j
    have hup := (tendsto_probabilityMeasure_pathSpace_iff.mp hν).1 u
    have hsub : ∀ t : ℕ,
        (ν : Measure (PathSpace W x)).real (UpCylinder u) =
          W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
            (W.umbrellaBeta d u.1.final (Int.natMod ((t : ℤ) - (u.1.length : ℤ)) d) /
              W.umbrellaBeta d x (t % d)) := fun t ↦ by
      have hm_atTop : Tendsto (fun m : ℕ ↦ m * d + t) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by nlinarith⟩
      have h1 : Tendsto (fun m : ℕ ↦ (W.uniformMeasure x (m * d + t)).real (UpCylinder u))
          atTop (𝓝 ((ν : Measure (PathSpace W x)).real (UpCylinder u))) :=
        (hup.comp hm_atTop).congr fun m ↦ by
          simp [coe_uniformProbMeasure W x hγ_pos]
      exact tendsto_nhds_unique h1 (tendsto_uniformMeasure_subseq hW hd hd_dvd x t u)
    have heq := (hsub i).symm.trans (hsub j)
    have hfac_pos : 0 < W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight :=
      mul_pos (zpow_pos hρ _) u.1.pathWeight_pos
    exact mul_left_cancel₀ hfac_pos.ne' heq
  · intro hbeta
    obtain ⟨μ, hμ⟩ := exists_infPath_tendsto_of_beta_eq hW hd hd_dvd x hbeta
    exact ⟨μ.map ofInfPath, hμ⟩

/-- **Theorem 5.7 (`thr:10`, repaired, infinite-path limit)**: `W.uniformProbMeasure x k`
converges weakly to a probability measure supported on infinite paths `InfPathFrom W x` if and
only if the normalized `umbrellaBeta` ratios are independent of the residue modulo `d`. -/
theorem tendsto_uniformMeasure_infPath_iff_of_isUmbrella [Fintype V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} (hW : W.IsUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    (x : V) :
    (∃ μ : ProbabilityMeasure (InfPathFrom W x),
      Tendsto (W.uniformProbMeasure x) atTop (𝓝 (μ.map ofInfPath))) ↔
      ∀ (u : FinPathFrom W x) (i j : ℕ),
        W.umbrellaBeta d u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) d) /
            W.umbrellaBeta d x (i % d) =
          W.umbrellaBeta d u.1.final (Int.natMod ((j : ℤ) - (u.1.length : ℤ)) d) /
            W.umbrellaBeta d x (j % d) :=
  ⟨fun ⟨μ, hμ⟩ ↦
      (tendsto_uniformMeasure_iff_of_isUmbrella hW hd hd_dvd x).mp ⟨μ.map ofInfPath, hμ⟩,
    exists_infPath_tendsto_of_beta_eq hW hd hd_dvd x⟩

private theorem finPath_vertex_mem_of_isFinalSet {W : WeightedDigraph V} {B : Set V}
    (hB : W.IsFinalSet B) {x : V} (hx : x ∈ B) (u : FinPathFrom W x)
    (i : Fin (u.1.length + 1)) : u.1.vertex i ∈ B := by
  refine (W.isFinalSet_def B).mp hB x hx (u.1.vertex i) ?_
  have h : ∀ j : Fin (u.1.length + 1), W.HasAccess x (u.1.vertex j) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      rw [show (⟨0, hj⟩ : Fin (u.1.length + 1)) = 0 from rfl, ← FinPath.initial_def, u.2]
      exact W.hasAccess_refl x
    | succ k ih =>
      have hk : k < u.1.length := Nat.lt_of_succ_lt_succ hj
      exact (ih (Nat.lt_trans hk (Nat.lt_succ_self _))).trans
        (W.hasAccess_of_edge (u.1.isEdge ⟨k, hk⟩))
  exact h i

private theorem pathWeightSumFrom_eq_subdigraph_of_isFinalSet [Finite V]
    {W : WeightedDigraph V} {B : Set V} (hB : W.IsFinalSet B) (x : B) (k : ℕ) :
    pathWeightSumFrom W x.1 k = pathWeightSumFrom (W.subdigraph B) x k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype (Bᶜ : Set V) := Fintype.ofFinite (Bᶜ : Set V)
  rw [pathWeightSumFrom_eq_sum_pow, pathWeightSumFrom_eq_sum_pow,
    ← Fintype.sum_equiv (Equiv.Set.sumCompl B) _ (fun y ↦ (W.adjMatrix ^ k) x.1 y)
      (fun _ ↦ rfl), Fintype.sum_sum_type]
  have hpow := pow_adjMatrix_of_isFinalSet hB k
  have h1 : (∑ y : B, (W.adjMatrix ^ k) x.1 (Equiv.Set.sumCompl B (Sum.inl y))) =
      ∑ y : B, ((W.subdigraph B).adjMatrix ^ k) x y :=
    Finset.sum_congr rfl fun y _ ↦ by
      simp [Equiv.Set.sumCompl_apply_inl, hpow.2.2.1 x y]
  have h2 : (∑ y : (Bᶜ : Set V), (W.adjMatrix ^ k) x.1 (Equiv.Set.sumCompl B (Sum.inr y))) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      simp [Equiv.Set.sumCompl_apply_inr, hpow.2.1 x y]
  rw [h1, h2, add_zero]

/-- **Theorem 5.7 (`thr:10`, basic-class case)**: if `x` belongs to a basic class `B` of an
umbrella digraph `W`, then `W.uniformProbMeasure x k` converges weakly to a probability measure on
`InfPathFrom W x` and the normalized `umbrellaBeta` ratio condition holds automatically. -/
theorem tendsto_uniformMeasure_of_mem_basicClass [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    {B : Set V} (hB : W.IsBasicClass B) {x : V} (hx : x ∈ B) :
    (∃ μ : ProbabilityMeasure (InfPathFrom W x),
      Tendsto (W.uniformProbMeasure x) atTop (𝓝 (μ.map ofInfPath))) ∧
      ∀ (u : FinPathFrom W x) (i j : ℕ),
        W.umbrellaBeta d u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) d) /
            W.umbrellaBeta d x (i % d) =
          W.umbrellaBeta d u.1.final (Int.natMod ((j : ℤ) - (u.1.length : ℤ)) d) /
            W.umbrellaBeta d x (j % d) := by
  let _ : Fintype B := Fintype.ofFinite B
  let _ : BorelSpace B := borelSpace_subtype_of_discrete' B
  have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
  have hγ_pos : 0 < W.gamma x := (gamma_eq_spectralRadius_of_isUmbrella hW x).symm ▸ hρ
  have hBfin : W.IsFinalClass B := (((W.isUmbrella_def).mp hW).2 B).mp hB
  obtain ⟨hBacc, hBset⟩ := isFinalClass_iff_isFinalSet.mp hBfin
  let WB := W.subdigraph B
  have hB_conn : WB.IsStronglyConnected := isStronglyConnected_subdigraph_of_isAccessClass hBacc
  have hB_sr : WB.spectralRadius = W.spectralRadius := ((W.isBasicClass_iff_of_fintype B).mp hB).2
  have hB_ρ : 0 < WB.spectralRadius := hB_sr.symm ▸ hρ
  let xB : B := ⟨x, hx⟩
  have _ : Nonempty B := ⟨xB⟩
  have hB_irr : WB.adjMatrix.IsIrreducible :=
    isIrreducible_of_isStronglyConnected_of_pos_spectralRadius hB_conn hB_ρ
  obtain ⟨ρB, rB, _, hρB, hrB_pos, _, hArB, _, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hB_irr
  have hρB_eq : ρB = WB.spectralRadius := by
    have h1 := Matrix.spectralRadius_eq_perronRoot hB_irr hrB_pos hArB
    have h2 : _root_.spectralRadius ℂ (WB.adjMatrix.map Complex.ofReal) =
        ENNReal.ofReal WB.spectralRadius := by
      rw [WB.spectralRadius_def, Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
    exact (ENNReal.ofReal_eq_ofReal_iff hρB.le hB_ρ.le).mp (h1.symm.trans h2)
  rw [hρB_eq] at hArB
  have hB_γ : 0 < WB.gamma xB := by
    rw [gamma_eq_spectralRadius_of_forall_hasAccess ((WB.isStronglyConnected_def).mp hB_conn xB)]
    exact hB_ρ
  let lift : FinPathFrom W x → FinPathFrom WB xB := fun u ↦
    ⟨{ length := u.1.length
       vertex := fun k ↦ ⟨u.1.vertex k, finPath_vertex_mem_of_isFinalSet hBset hx u k⟩
       isEdge := fun k ↦ ((WB.edge_iff _ _).mpr <| by
         simpa [WB, subdigraph_weight] using (W.edge_iff _ _).mp (u.1.isEdge k)) },
     (FinPath.initial_def _).trans (Subtype.ext ((FinPath.initial_def u.1).symm.trans u.2))⟩
  let t : FinPathFrom W x → ℝ := fun u ↦
    WB.spectralRadius ^ (-((lift u).1.length : ℤ)) * (lift u).1.pathWeight *
      (rB (lift u).1.final / rB xB)
  have hup : ∀ u : FinPathFrom W x,
      Tendsto (fun k : ℕ ↦ (W.uniformProbMeasure x k : Measure (PathSpace W x)).real
        (UpCylinder u)) atTop (𝓝 (t u)) := fun u ↦ by
    have hlimB := tendsto_uniformMeasure_upCylinder_of_isStronglyConnected hB_conn hB_ρ hrB_pos hArB
      xB (lift u)
    refine hlimB.congr' ?_
    filter_upwards [eventually_ge_atTop u.1.length] with k hk
    have hk' : (lift u).1.length ≤ k := hk
    have hwt : (lift u).1.pathWeight = u.1.pathWeight := by
      simp [lift, FinPath.pathWeight_def, WB, subdigraph_weight]
    have hfin : (lift u).1.final.1 = u.1.final :=
      (congrArg Subtype.val (FinPath.final_def (lift u).1)).trans (FinPath.final_def u.1).symm
    rw [coe_uniformProbMeasure W x hγ_pos k, uniformMeasure_upCylinder W x hγ_pos u hk,
      uniformMeasure_upCylinder WB xB hB_γ (lift u) hk', ← hfin, hwt,
      show pathWeightSumFrom W (lift u).1.final.1 (k - u.1.length) =
          pathWeightSumFrom WB (lift u).1.final (k - (lift u).1.length) from
        pathWeightSumFrom_eq_subdigraph_of_isFinalSet hBset (lift u).1.final (k - u.1.length),
      show pathWeightSumFrom W x k = pathWeightSumFrom WB xB k from
        pathWeightSumFrom_eq_subdigraph_of_isFinalSet hBset xB k]
  obtain ⟨μ, hμ⟩ := tendsto_uniformProbMeasure_infPath_of_tendsto_upCylinder W x hγ_pos t hup
  exact ⟨⟨μ, hμ⟩, (tendsto_uniformMeasure_infPath_iff_of_isUmbrella hW hd hd_dvd x).mp ⟨μ, hμ⟩⟩

end UmbrellaUniform

end WeightedDigraph

end Papers.arxiv_2410_01863
