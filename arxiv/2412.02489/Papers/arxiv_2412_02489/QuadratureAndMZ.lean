module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Star

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2412_02489.RescaledDesigns

/-!
# Exact Marcinkiewicz–Zygmund Inequalities and Complex Tchakaloff Quadrature

This module formalizes Section 4 ("Application: Exact Marcinkiewicz-Zygmund inequalities and
quadrature") of Bartel, Kämmerer, Pozharska, Schäfer, and Ullrich
(`arXiv:2412.02489v1`):

1. **Exact $L_2$ Marcinkiewicz–Zygmund discretization for arbitrary subspaces**:
   `Papers.arxiv_2412_02489.finrank_span_mul_star_le_sq`,
   `Papers.arxiv_2412_02489.exists_exact_l2_mz_of_subspace`, and the strictly-positive-weight
   companion `Papers.arxiv_2412_02489.exists_pos_exact_l2_mz_of_subspace`, valid for arbitrary
   Borel probability measures (including measures with degenerate support) on compact spaces by
   restricting to the compact $\mu$-conull common zero locus of the $L_2(\mu)$-vanishing kernel
   of $V$.
2. **Exact inner-product discretization**:
   `Papers.arxiv_2412_02489.exists_exact_inner_discretization_of_subspace`, derived via complex
   polarization from `Papers.arxiv_2412_02489.exists_exact_l2_mz_of_subspace`.
3. **Complex Tchakaloff quadrature**:
   `Papers.arxiv_2412_02489.exists_complex_tchakaloff_quadrature`, combining exact
   inner-product discretization on $V \sqcup \mathrm{span}_{\mathbb{C}}\{\mathbf{1}_\Omega\}$ with a
   Carathéodory reduction in $\mathbb{C}^n \cong \mathbb{R}^{2n}$ to at most $2n + 1$ nodes.
4. **Exact even-$L_p$ Marcinkiewicz–Zygmund discretization (complex, real, and counterexample)**:
   `Papers.arxiv_2412_02489.exists_exact_even_mz_complex` (sharp complex bound
   $N_0 \le \binom{n + p/2 - 1}{p/2}^2$),
   `Papers.arxiv_2412_02489.exists_exact_even_mz_real` (real-subspace bound
   $N_0 \le \binom{n + p - 1}{p}$), and
   `Papers.arxiv_2412_02489.exists_counterexample_even_mz_complex` (explicit counterexample on
   $\Omega = \mathrm{Fin}\,16$ at $n = 2, p = 6$).

## Main declarations

* `Papers.arxiv_2412_02489.finrank_span_mul_star_le_sq`,
  `Papers.arxiv_2412_02489.exists_exact_l2_mz_of_subspace`,
  `Papers.arxiv_2412_02489.exists_pos_exact_l2_mz_of_subspace`.
* `Papers.arxiv_2412_02489.exists_exact_inner_discretization_of_subspace`.
* `Papers.arxiv_2412_02489.exists_complex_tchakaloff_quadrature`.
* `Papers.arxiv_2412_02489.exists_exact_even_mz_complex`,
  `Papers.arxiv_2412_02489.exists_exact_even_mz_real`,
  `Papers.arxiv_2412_02489.exists_counterexample_even_mz_complex`.

## Source correspondence

`arXiv:2412.02489v1`, Section 4 (`\label{sec:MZ_inequalities}`, lines 869–999):
* Theorem 4.1 (`\label{exactmz}`, lines 874–884):
  `Papers.arxiv_2412_02489.finrank_span_mul_star_le_sq`,
  `Papers.arxiv_2412_02489.exists_exact_l2_mz_of_subspace`,
  `Papers.arxiv_2412_02489.exists_pos_exact_l2_mz_of_subspace`.
* Corollary 4.2 (`\label{product_of_functions}`, lines 888–910):
  `Papers.arxiv_2412_02489.exists_exact_inner_discretization_of_subspace`.
* Theorem 4.3 (`\label{quadrature_formula}`, lines 915–957):
  `Papers.arxiv_2412_02489.exists_complex_tchakaloff_quadrature`.
* Corollary 4.4 (`\label{even_MZ}`, lines 961–991):
  `Papers.arxiv_2412_02489.exists_exact_even_mz_complex`,
  `Papers.arxiv_2412_02489.exists_exact_even_mz_real`,
  `Papers.arxiv_2412_02489.exists_counterexample_even_mz_complex`.

## Formalization Notes

* **Statement discrepancy in Corollary 4.4 (`\label{even_MZ}`, `arXiv:2412.02489v1`,
  lines 961–984)**: Corollary 4.4 states $N \le 2\binom{n + p - 1}{p}$ (and line 984 derives
  $N \le \binom{n + p - 1}{p}$) for a complex-valued $n$-dimensional subspace
  $V_n \subset C(\Omega)$ and even $p$, because line 977 bounds
  $\dim\mathrm{span}\{f \cdot g : f, g \in W_n\}$ rather than the conjugate-product dimension
  $\dim\mathrm{span}\{f \cdot \overline{g} : f, g \in W_n\}$ required by Theorem 4.1. When $V_n$
  consists of real-valued functions, $\overline{g} = g$ holds and
  the bound $N \le \binom{n + p - 1}{p}$ is valid
  (`Papers.arxiv_2412_02489.exists_exact_even_mz_real`). For general complex-valued $V_n$,
  products $f \cdot \overline{g}$ mix degree-$p/2$ holomorphic and anti-holomorphic factors,
  yielding the repaired bound $N \le \binom{n + p/2 - 1}{p/2}^2$
  (`Papers.arxiv_2412_02489.exists_exact_even_mz_complex`). On $\Omega = \mathrm{Fin}\,16$
  with uniform probability measure at $n = 2$ and $p = 6$, no node count $N + 1$ with
  $N \le 2\binom{2 + 6 - 1}{6} = 14$ (so $N + 1 \le 15 < 16$) admits an exact $L_6$-discretization
  for $V_2 = \mathrm{span}_{\mathbb{C}}\{1, z\}$ under any real weights
  (`Papers.arxiv_2412_02489.exists_counterexample_even_mz_complex`).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2412_02489

/-! ### Algebraic helpers for spans, polarization, and symmetric products -/

section AlgebraicHelpers

private lemma finrank_span_range_le_card {R M ι : Type*} [DivisionRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] (f : ι → M) :
    Module.finrank R (Submodule.span R (Set.range f)) ≤ Fintype.card ι := by
  classical
  refine (finrank_span_le_card (Set.range f)).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le

private lemma complex_polarization_norm_sq (a b : ℂ) :
    a * star b =
      (1 / 4 : ℂ) * (((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ)) +
      (Complex.I / 4) *
        (((‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) - ((‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ)) := by
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [hnorm, star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I]
  ring_nf; simp [Complex.I_sq]; ring

private lemma mul_mem_span_sym_prod {A : Type*} [CommRing A] [Algebra ℂ A] {n q : ℕ}
    (φ : Fin n → A) {f g : A} (hf : f ∈ Submodule.span ℂ (Set.range φ))
    (hg : g ∈ Submodule.span ℂ
      (Set.range fun s : Sym (Fin n) q ↦ ((s : Multiset (Fin n)).map φ).prod)) :
    f * g ∈ Submodule.span ℂ
      (Set.range fun s : Sym (Fin n) (q + 1) ↦ ((s : Multiset (Fin n)).map φ).prod) := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨j, rfl⟩
    induction hg using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨s, rfl⟩
      refine Submodule.subset_span ⟨j ::ₛ s, ?_⟩
      change ((j ::ₛ s : Multiset (Fin n)).map φ).prod = φ j * ((s : Multiset (Fin n)).map φ).prod
      rw [Sym.coe_cons, Multiset.map_cons, Multiset.prod_cons]
    | zero => simp
    | add h₁ h₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul c h₁ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | smul c u₁ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

private lemma pow_mem_span_sym_prod {A : Type*} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (φ : Fin n → A) {f : A} (hf : f ∈ Submodule.span ℂ (Set.range φ)) :
    ∀ q : ℕ, f ^ q ∈ Submodule.span ℂ
      (Set.range fun s : Sym (Fin n) q ↦ ((s : Multiset (Fin n)).map φ).prod)
  | 0 => by rw [pow_zero]; exact Submodule.subset_span ⟨Sym.nil, by simp⟩
  | q + 1 => by rw [pow_succ']; exact mul_mem_span_sym_prod φ hf (pow_mem_span_sym_prod φ hf q)

end AlgebraicHelpers

/-! ### Pairwise conjugate-product dimension bound -/

section PairConjSpanDim

variable {Ω : Type*} [TopologicalSpace Ω]

private lemma span_mul_star_eq_span_basis (V : Submodule ℂ C(Ω, ℂ))
    {n : ℕ} (b : Module.Basis (Fin n) ℂ V) :
    Submodule.span ℂ {h : C(Ω, ℂ) | ∃ f ∈ V, ∃ g ∈ V, h = f * star g} =
      Submodule.span ℂ
        (Set.range fun p : Fin n × Fin n ↦ (b p.1 : C(Ω, ℂ)) * star (b p.2 : C(Ω, ℂ))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro h ⟨f, hf, g, hg, rfl⟩
    let cf : Fin n → ℂ := b.repr ⟨f, hf⟩
    let cg : Fin n → ℂ := b.repr ⟨g, hg⟩
    have hf_eq : f = ∑ j : Fin n, cf j • (b j : C(Ω, ℂ)) := by
      simpa only [cf, Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨f, hf⟩).symm
    have hg_eq : g = ∑ l : Fin n, cg l • (b l : C(Ω, ℂ)) := by
      simpa only [cg, Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨g, hg⟩).symm
    have hstar : star g = ∑ l : Fin n, star (cg l) • star (b l : C(Ω, ℂ)) := by
      rw [hg_eq, star_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ext y; simp
    change f * star g ∈ _
    rw [hf_eq, hstar, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    have hterm : (cf j • (b j : C(Ω, ℂ))) * (star (cg l) • star (b l : C(Ω, ℂ))) =
        (cf j * star (cg l)) • ((b j : C(Ω, ℂ)) * star (b l : C(Ω, ℂ))) := by
      ext y
      simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.star_apply,
        smul_eq_mul, Complex.star_def]
      ring
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, l), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨j, l⟩, rfl⟩
    exact Submodule.subset_span ⟨b j, (b j).2, b l, (b l).2, rfl⟩

/-- For any finite-dimensional complex subspace `V ⊆ C(Ω, ℂ)` of dimension `n`, the complex span of
pairwise conjugate products `{f * star g | f, g ∈ V}` is finite-dimensional of dimension at most
`n ^ 2`. -/
theorem finrank_span_mul_star_le_sq (V : Submodule ℂ C(Ω, ℂ)) [FiniteDimensional ℂ V] {n : ℕ}
    (hV : Module.finrank ℂ V = n) :
    Module.finrank ℂ (Submodule.span ℂ {h : C(Ω, ℂ) | ∃ f ∈ V, ∃ g ∈ V, h = f * star g}) ≤
      n ^ 2 := by
  let b : Module.Basis (Fin n) ℂ V := Module.finBasisOfFinrankEq ℂ V hV
  rw [span_mul_star_eq_span_basis V b]
  exact (finrank_span_range_le_card _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, sq])

end PairConjSpanDim

/-! ### Exact $L_2$-MZ, inner-product discretization, Tchakaloff quadrature, and even-$L_p$-MZ -/

section CompactProbabilityMZ

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

private noncomputable def toLpLinearMap (μ : Measure Ω) [IsFiniteMeasure μ] :
    C(Ω, ℂ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (continuous_memLp_two_of_compactSpace (μ := μ) f).toLp f
  map_add' f g :=
    (continuous_memLp_two_of_compactSpace (μ := μ) f).toLp_add
      (continuous_memLp_two_of_compactSpace (μ := μ) g)
  map_smul' c f := by
    rw [RingHom.id_apply]
    exact ((continuous_memLp_two_of_compactSpace (μ := μ) (c • f)).toLp_congr
      ((continuous_memLp_two_of_compactSpace (μ := μ) f).const_smul c)
      (Filter.Eventually.of_forall fun _ ↦ rfl)).trans
      ((continuous_memLp_two_of_compactSpace (μ := μ) f).toLp_const_smul c)

private lemma coeFn_toLpLinearMap (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω, ℂ)) :
    (toLpLinearMap μ f : Ω → ℂ) =ᵐ[μ] f :=
  (continuous_memLp_two_of_compactSpace (μ := μ) f).coeFn_toLp

private lemma integral_norm_sq_eq_lp_norm_sq (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω, ℂ)) :
    ∫ y, ‖f y‖ ^ 2 ∂μ = ‖toLpLinearMap μ f‖ ^ 2 := by
  have hinner : @inner ℂ (Lp ℂ 2 μ) _ (toLpLinearMap μ f) (toLpLinearMap μ f) =
      ∫ y, ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toLpLinearMap μ f] with y hy
    rw [hy, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
  rw [inner_self_eq_norm_sq_to_K, integral_complex_ofReal] at hinner
  simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    using (congrArg Complex.re hinner).symm

/-- **Unconditional exact $L_2$ Marcinkiewicz–Zygmund discretization for subspaces**: for any Borel
probability measure `μ` on a compact space `Ω` and any `n`-dimensional complex subspace
`V ⊆ C(Ω, ℂ)`, with `N = dim_ℂ span_ℂ {f * star g | f, g ∈ V}`, one has `N ≤ n ^ 2` and there exist
`N₀ ≤ N`, nodes `x : Fin (N₀ + 1) → Ω`, and nonnegative weights `w : Fin (N₀ + 1) → ℝ` summing to
`1` such that `∫ y, ‖f y‖ ^ 2 ∂μ = ∑ i, w i * ‖f (x i)‖ ^ 2` for every `f ∈ V`. -/
theorem exists_exact_l2_mz_of_subspace (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℂ C(Ω, ℂ)) [FiniteDimensional ℂ V] {n : ℕ}
    (hV : Module.finrank ℂ V = n) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ {h : C(Ω, ℂ) | ∃ f ∈ V, ∃ g ∈ V, h = f * star g})
    N ≤ n ^ 2 ∧
      ∃ N₀ ≤ N, ∃ (x : Fin (N₀ + 1) → Ω) (w : Fin (N₀ + 1) → ℝ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ f ∈ V, ∫ y, ‖f y‖ ^ 2 ∂μ = ∑ i : Fin (N₀ + 1), w i * ‖f (x i)‖ ^ 2 := by
  intro N
  refine ⟨finrank_span_mul_star_le_sq V hV, ?_⟩
  let T : V →ₗ[ℂ] Lp ℂ 2 μ := (toLpLinearMap μ).domRestrict V
  let W : Submodule ℂ V := LinearMap.ker T
  let bW : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W := Module.finBasis ℂ W
  let K : Set Ω := ⋂ h : W, {y : Ω | (h.1 : C(Ω, ℂ)) y = 0}
  have hK_closed : IsClosed K :=
    isClosed_iInter fun h : W ↦ isClosed_eq (h.1 : C(Ω, ℂ)).continuous continuous_const
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hK_ae : ∀ᵐ y ∂μ, y ∈ K := by
    have hb_ae : ∀ j : Fin (Module.finrank ℂ W), ∀ᵐ y ∂μ, ((bW j).1.1 : C(Ω, ℂ)) y = 0 := fun j ↦ by
      have hker : T (bW j).1 = 0 := (bW j).2
      have hcoe := coeFn_toLpLinearMap μ (bW j).1.1
      change (T (bW j).1 : Ω → ℂ) =ᵐ[μ] ((bW j).1.1 : C(Ω, ℂ)) at hcoe
      rw [hker] at hcoe
      filter_upwards [hcoe, Lp.coeFn_zero ℂ 2 μ] with y hy hz
      exact hy.symm.trans hz
    filter_upwards [Filter.eventually_all.mpr hb_ae] with y hy
    rw [Set.mem_iInter]
    intro h
    have hh : ((h : V) : C(Ω, ℂ)) =
        ∑ j : Fin (Module.finrank ℂ W), bW.repr h j • ((bW j).1.1 : C(Ω, ℂ)) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg (fun v : W ↦ ((v : V) : C(Ω, ℂ))) (bW.sum_repr h).symm
    rw [Set.mem_ofPred_eq, hh, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hy j]
  have hK_full : μ K = 1 := by
    have hcompl : μ Kᶜ = 0 := by rwa [ae_iff] at hK_ae
    have hadd := measure_add_measure_compl hK_meas (μ := μ)
    rwa [hcompl, add_zero, measure_univ] at hadd
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have hemb : MeasurableEmbedding (Subtype.val : K → Ω) := MeasurableEmbedding.subtype_coe hK_meas
  let ν : Measure K := Measure.comap Subtype.val μ
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [hemb.comap_apply, Subtype.coe_image_univ, hK_full]⟩
  let R : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range T
  have hR_fin : FiniteDimensional ℂ R := Module.Finite.range T
  let k : ℕ := Module.finrank ℂ R
  let e : OrthonormalBasis (Fin k) ℂ R := stdOrthonormalBasis ℂ R
  choose u hu using fun j : Fin k ↦ (e j).2
  let ψK : Fin k → C(K, ℂ) := fun j ↦
    ⟨fun y ↦ (u j : C(Ω, ℂ)) y.1, (u j : C(Ω, ℂ)).continuous.comp continuous_subtype_val⟩
  have hψK_orth : ∀ j l : Fin k, ∫ y : K, ψK j y * star (ψK l y) ∂ν = if j = l then 1 else 0 := by
    intro j l
    change ∫ y : K, (u j : C(Ω, ℂ)) y.1 * star ((u l : C(Ω, ℂ)) y.1)
      ∂(Measure.comap Subtype.val μ) = if j = l then 1 else 0
    rw [integral_subtype_comap hK_meas fun y : Ω ↦ (u j : C(Ω, ℂ)) y * star ((u l : C(Ω, ℂ)) y)]
    have hres : Measure.restrict μ K = μ := Measure.restrict_eq_self_of_ae_mem hK_ae
    change ∫ y in K, (u j : C(Ω, ℂ)) y * star ((u l : C(Ω, ℂ)) y) ∂μ = if j = l then 1 else 0
    rw [hres]
    have hinner : @inner ℂ (Lp ℂ 2 μ) _ (T (u l)) (T (u j)) =
        ∫ y, (u j : C(Ω, ℂ)) y * star ((u l : C(Ω, ℂ)) y) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toLpLinearMap μ (u l).1, coeFn_toLpLinearMap μ (u j).1] with y hl hj
      change @inner ℂ ℂ _ (toLpLinearMap μ (u l).1 y) (toLpLinearMap μ (u j).1 y) = _
      rw [hl, hj]; simp
    rw [← hinner, hu l, hu j]
    have horth := orthonormal_iff_ite.mp e.orthonormal l j
    rw [Submodule.coe_inner] at horth
    rw [horth]
    by_cases hjl : j = l <;> simp [hjl, eq_comm]
  obtain ⟨z, w, hw, hw_sum, hgram⟩ := exists_discrete_orthonormal_of_measure ν ψK hψK_orth
  let N₀ := Module.finrank ℂ
    (Submodule.span ℂ (Set.range fun p : Fin k × Fin k ↦ fun y : K ↦ ψK p.1 y * star (ψK p.2 y)))
  have hN₀_le : N₀ ≤ N := by
    let P : Submodule ℂ C(Ω, ℂ) :=
      Submodule.span ℂ {h : C(Ω, ℂ) | ∃ f ∈ V, ∃ g ∈ V, h = f * star g}
    let b : Module.Basis (Fin n) ℂ V := Module.finBasisOfFinrankEq ℂ V hV
    have hP_fin : FiniteDimensional ℂ P := by
      rw [show P = _ from span_mul_star_eq_span_basis V b]
      exact Module.Finite.span_of_finite ℂ (Set.finite_range _)
    let res : C(Ω, ℂ) →ₗ[ℂ] (K → ℂ) :=
      { toFun := fun h y ↦ h y.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hsub : Submodule.span ℂ
        (Set.range fun p : Fin k × Fin k ↦ fun y : K ↦ ψK p.1 y * star (ψK p.2 y)) ≤
        P.map res := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨j, l⟩, rfl⟩
      exact ⟨(u j : C(Ω, ℂ)) * star (u l : C(Ω, ℂ)),
        Submodule.subset_span ⟨(u j).1, (u j).2, (u l).1, (u l).2, rfl⟩, rfl⟩
    exact (Submodule.finrank_mono hsub).trans (P.finrank_map_le res)
  refine ⟨N₀, hN₀_le, fun i ↦ (z i).1, w, hw, hw_sum, fun f hf ↦ ?_⟩
  let vR : R := ⟨T ⟨f, hf⟩, LinearMap.mem_range_self T ⟨f, hf⟩⟩
  let c : Fin k → ℂ := fun j ↦ @inner ℂ R _ (e j) vR
  have hdiff_ker : ⟨f, hf⟩ - ∑ j : Fin k, c j • u j ∈ W := by
    change T (⟨f, hf⟩ - ∑ j : Fin k, c j • u j) = 0
    rw [map_sub, map_sum]
    have hsum : ∑ j : Fin k, T (c j • u j) = (vR : Lp ℂ 2 μ) := by
      have hrepr := congrArg (Subtype.val : R → Lp ℂ 2 μ) (e.sum_repr' vR)
      rw [Submodule.coe_sum] at hrepr
      exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hu j, SetLike.val_smul]) hrepr
    rw [hsum, sub_self]
  have hf_on_K : ∀ y : K, f y.1 = ∑ j : Fin k, c j * ψK j y := fun y ↦ by
    have hy0 : (((⟨f, hf⟩ - ∑ j : Fin k, c j • u j : V) : C(Ω, ℂ)) y.1) = 0 :=
      Set.mem_iInter.mp y.2 ⟨_, hdiff_ker⟩
    rw [Submodule.coe_sub, Submodule.coe_sum, ContinuousMap.sub_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, sub_eq_zero] at hy0
    exact hy0.trans (Finset.sum_congr rfl fun j _ ↦ by simp [ψK])
  have hint_eq : ∫ y, ‖f y‖ ^ 2 ∂μ = ∑ j : Fin k, ‖c j‖ ^ 2 := by
    rw [integral_norm_sq_eq_lp_norm_sq μ f]
    change ‖(vR : Lp ℂ 2 μ)‖ ^ 2 = ∑ j : Fin k, ‖c j‖ ^ 2
    rw [Submodule.norm_coe, ← e.sum_sq_norm_inner_right vR]
  have hdisc_eq : ∑ i : Fin (N₀ + 1), w i * ‖f (z i).1‖ ^ 2 = ∑ j : Fin k, ‖c j‖ ^ 2 := by
    have hquad := star_dotProduct_discreteGramian_mulVec (fun j y ↦ ψK j y) w z (star c)
    rw [hgram, Matrix.one_mulVec, star_star] at hquad
    have hlhs : (c ⬝ᵥ star c).re = ∑ j : Fin k, ‖c j‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
    have hrhs : (∑ i : Fin (N₀ + 1),
        (w i : ℂ) * (‖∑ j : Fin k, star ((star c) j) * ψK j (z i)‖ ^ 2 : ℂ)).re =
        ∑ i : Fin (N₀ + 1), w i * ‖f (z i).1‖ ^ 2 := by
      have hterm : ∀ i : Fin (N₀ + 1),
          ∑ j : Fin k, star ((star c) j) * ψK j (z i) = f (z i).1 := fun i ↦
        (Finset.sum_congr rfl fun j _ ↦ by rw [Pi.star_apply, star_star]).trans
          (hf_on_K (z i)).symm
      simp_rw [hterm, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
    exact hrhs.symm.trans ((congrArg Complex.re hquad).symm.trans hlhs)
  exact hint_eq.trans hdisc_eq.symm

/-- **Strictly-positive-weight companion to
`Papers.arxiv_2412_02489.exists_exact_l2_mz_of_subspace`**:
filtering out zero weights yields `1 ≤ K ≤ N₀ + 1` nodes `x : Fin K → Ω` and strictly positive
weights `w : Fin K → ℝ` summing to `1` such that
`∫ y, ‖f y‖ ^ 2 ∂μ = ∑ i : Fin K, w i * ‖f (x i)‖ ^ 2` for every `f ∈ V`. -/
theorem exists_pos_exact_l2_mz_of_subspace (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℂ C(Ω, ℂ)) [FiniteDimensional ℂ V] {n : ℕ}
    (hV : Module.finrank ℂ V = n) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ {h : C(Ω, ℂ) | ∃ f ∈ V, ∃ g ∈ V, h = f * star g})
    N ≤ n ^ 2 ∧
      ∃ N₀ ≤ N, ∃ K : ℕ, 1 ≤ K ∧ K ≤ N₀ + 1 ∧
        ∃ (x : Fin K → Ω) (w : Fin K → ℝ),
          (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
          ∀ f ∈ V, ∫ y, ‖f y‖ ^ 2 ∂μ = ∑ i : Fin K, w i * ‖f (x i)‖ ^ 2 := by
  classical
  obtain ⟨hN_le, N₀, hN₀, x₀, w₀, hw₀, hw₀_sum, hmz⟩ := exists_exact_l2_mz_of_subspace μ V hV
  let S : Finset (Fin (N₀ + 1)) := Finset.univ.filter fun i ↦ 0 < w₀ i
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hall0 : ∀ i : Fin (N₀ + 1), w₀ i = 0 := fun i ↦ by
      have hi : i ∉ S := by rw [hEmp]; exact Finset.notMem_empty i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hw₀ i)
    simp [hall0] at hw₀_sum
  have hK_ge : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hK_le : S.card ≤ N₀ + 1 := (Finset.card_filter_le _ _).trans (by rw [Finset.card_fin])
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨hN_le, N₀, hN₀, S.card, hK_ge, hK_le, fun j ↦ x₀ (e j).1, fun j ↦ w₀ (e j).1,
    fun j ↦ (Finset.mem_filter.mp (e j).2).2, ?_, fun f hf ↦ ?_⟩
  · have hsub : ∑ j : Fin S.card, w₀ (e j).1 = ∑ i ∈ S, w₀ i := by
      rw [← Finset.sum_coe_sort S]
      exact Equiv.sum_comp e fun s : S ↦ w₀ s.1
    rw [hsub, ← hw₀_sum]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hw₀ i)
  · rw [hmz f hf]
    have hsub : ∑ j : Fin S.card, w₀ (e j).1 * ‖f (x₀ (e j).1)‖ ^ 2 =
        ∑ i ∈ S, w₀ i * ‖f (x₀ i)‖ ^ 2 := by
      rw [← Finset.sum_coe_sort S]
      exact Equiv.sum_comp e fun s : S ↦ w₀ s.1 * ‖f (x₀ s.1)‖ ^ 2
    rw [hsub]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [le_antisymm hi (hw₀ i), zero_mul]

/-- **Exact discretization of the $L_2(\mu)$ inner product**: for any Borel probability measure
`μ` on a compact space `Ω` and any `n`-dimensional complex subspace `V ⊆ C(Ω, ℂ)`, there exist
`N₀ ≤ n ^ 2`, nodes `x : Fin (N₀ + 1) → Ω`, and nonnegative weights `w : Fin (N₀ + 1) → ℝ` summing
to `1` such that `∫ y, f y * star (g y) ∂μ = ∑ i, (w i : ℂ) * f (x i) * star (g (x i))` for all
`f, g ∈ V`. -/
theorem exists_exact_inner_discretization_of_subspace (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℂ C(Ω, ℂ)) [FiniteDimensional ℂ V] {n : ℕ}
    (hV : Module.finrank ℂ V = n) :
    ∃ N₀ ≤ n ^ 2, ∃ (x : Fin (N₀ + 1) → Ω) (w : Fin (N₀ + 1) → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ f ∈ V, ∀ g ∈ V,
        ∫ y, f y * star (g y) ∂μ =
          ∑ i : Fin (N₀ + 1), (w i : ℂ) * f (x i) * star (g (x i)) := by
  obtain ⟨hN_le, N₀, hN₀, x, w, hw, hw_sum, hmz⟩ := exists_exact_l2_mz_of_subspace μ V hV
  refine ⟨N₀, hN₀.trans hN_le, x, w, hw, hw_sum, fun f hf g hg ↦ ?_⟩
  have hintC : ∀ h : C(Ω, ℂ), Integrable (fun y : Ω ↦ ((‖h y‖ ^ 2 : ℝ) : ℂ)) μ := fun h ↦
    (integrable_mul_star_of_continuous_compact (μ := μ) h h).congr
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow])
  have hmzC : ∀ h ∈ V,
      ∫ y, ((‖h y‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ∑ i : Fin (N₀ + 1), (w i : ℂ) * ((‖h (x i)‖ ^ 2 : ℝ) : ℂ) := fun h hh ↦ by
    rw [integral_complex_ofReal, hmz h hh]; push_cast; rfl
  have hf1 : f + g ∈ V := V.add_mem hf hg
  have hf2 : f - g ∈ V := V.sub_mem hf hg
  have hf3 : f + Complex.I • g ∈ V := V.add_mem hf (V.smul_mem Complex.I hg)
  have hf4 : f - Complex.I • g ∈ V := V.sub_mem hf (V.smul_mem Complex.I hg)
  have hpol_fun : (fun y : Ω ↦ f y * star (g y)) = fun y ↦
      (1 / 4 : ℂ) * (((‖(f + g) y‖ ^ 2 : ℝ) : ℂ) - ((‖(f - g) y‖ ^ 2 : ℝ) : ℂ)) +
      (Complex.I / 4) * (((‖(f + Complex.I • g) y‖ ^ 2 : ℝ) : ℂ) -
        ((‖(f - Complex.I • g) y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    simpa only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul] using complex_polarization_norm_sq (f y) (g y)
  have hint1 : Integrable (fun y : Ω ↦
      (1 / 4 : ℂ) * (((‖(f + g) y‖ ^ 2 : ℝ) : ℂ) - ((‖(f - g) y‖ ^ 2 : ℝ) : ℂ))) μ :=
    ((hintC (f + g)).sub (hintC (f - g))).const_mul _
  have hint2 : Integrable (fun y : Ω ↦
      (Complex.I / 4) * (((‖(f + Complex.I • g) y‖ ^ 2 : ℝ) : ℂ) -
        ((‖(f - Complex.I • g) y‖ ^ 2 : ℝ) : ℂ))) μ :=
    ((hintC (f + Complex.I • g)).sub (hintC (f - Complex.I • g))).const_mul _
  rw [hpol_fun, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_sub (hintC (f + g)) (hintC (f - g)),
    integral_sub (hintC (f + Complex.I • g)) (hintC (f - Complex.I • g)),
    hmzC _ hf1, hmzC _ hf2, hmzC _ hf3, hmzC _ hf4,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt := complex_polarization_norm_sq (f (x i)) (g (x i))
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  linear_combination (w i : ℂ) * hpt.symm

/-- **Complex Tchakaloff quadrature**: for any Borel probability measure `μ` on a compact space `Ω`
and any `n`-dimensional complex subspace `V ⊆ C(Ω, ℂ)`, there exist `N₀ ≤ 2 * n`, nodes
`x : Fin (N₀ + 1) → Ω`, and nonnegative weights `w : Fin (N₀ + 1) → ℝ` summing to `1` such that
`∫ y, f y ∂μ = ∑ i, (w i : ℂ) * f (x i)` for every `f ∈ V`. -/
theorem exists_complex_tchakaloff_quadrature (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℂ C(Ω, ℂ)) [FiniteDimensional ℂ V] {n : ℕ}
    (hV : Module.finrank ℂ V = n) :
    ∃ N₀ ≤ 2 * n, ∃ (x : Fin (N₀ + 1) → Ω) (w : Fin (N₀ + 1) → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ f ∈ V, ∫ y, f y ∂μ = ∑ i : Fin (N₀ + 1), (w i : ℂ) * f (x i) := by
  classical
  let V₁ : Submodule ℂ C(Ω, ℂ) := V ⊔ Submodule.span ℂ {(1 : C(Ω, ℂ))}
  obtain ⟨M, -, y, β, hβ, hβ_sum, hinner⟩ :=
    exists_exact_inner_discretization_of_subspace μ V₁ rfl
  have h1_mem : (1 : C(Ω, ℂ)) ∈ V₁ :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hstep1 : ∀ f ∈ V, ∫ z, f z ∂μ = ∑ j : Fin (M + 1), (β j : ℂ) * f (y j) := fun f hf ↦ by
    simpa only [ContinuousMap.one_apply, star_one, mul_one] using
      hinner f (Submodule.mem_sup_left hf) 1 h1_mem
  let φ : Module.Basis (Fin n) ℂ V := Module.finBasisOfFinrankEq ℂ V hV
  let v : Fin (M + 1) → (Fin n → ℂ) := fun j k ↦ (φ k : C(Ω, ℂ)) (y j)
  let b : Fin n → ℂ := fun k ↦ ∫ z, (φ k : C(Ω, ℂ)) z ∂μ
  have hb_eq : b = ∑ j : Fin (M + 1), β j • v j := by
    funext k; rw [Finset.sum_apply]
    simpa only [b, v, Pi.smul_apply, Complex.real_smul] using hstep1 (φ k) (φ k).2
  have hb_mem : b ∈ convexHull ℝ (Set.range v) := by
    rw [hb_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hβ j) hβ_sum
      fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩
  obtain ⟨κ, _, zE, w₀, hzs, haff, hw₀, hw₁, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hb_mem
  have hκ_pos : 0 < Fintype.card κ := by
    by_contra h0
    have hEmp : IsEmpty κ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    simp at hw₁
  have hfinrank_R : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
    rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex, smul_eq_mul, mul_comm]
  have hcard_le : Fintype.card κ ≤ 2 * n + 1 := by
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range zE)) ≤ Module.finrank ℝ (Fin n → ℂ) :=
      Submodule.finrank_le _
    omega
  let N₀ : ℕ := Fintype.card κ - 1
  have hcard_eq : Fintype.card κ = N₀ + 1 := by omega
  have hN₀_le : N₀ ≤ 2 * n := by omega
  let e : Fin (N₀ + 1) ≃ κ := (Fintype.equivFinOfCardEq hcard_eq).symm
  choose idx hidx using fun i : κ ↦ hzs (Set.mem_range_self i)
  let x : Fin (N₀ + 1) → Ω := fun i ↦ y (idx (e i))
  let w : Fin (N₀ + 1) → ℝ := fun i ↦ w₀ (e i)
  have hb_quad : ∀ k : Fin n,
      ∫ z, (φ k : C(Ω, ℂ)) z ∂μ = ∑ i : Fin (N₀ + 1), (w i : ℂ) * (φ k : C(Ω, ℂ)) (x i) := by
    intro k
    have hk := congrFun hsum.symm k
    rw [Finset.sum_apply] at hk
    refine hk.trans ((Equiv.sum_comp e fun s : κ ↦ (w₀ s • zE s) k).symm.trans ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun (hidx (e i)) k
    simp only [w, x, v, Pi.smul_apply, Complex.real_smul] at hi ⊢
    rw [hi]
  refine ⟨N₀, hN₀_le, x, w, fun i ↦ (hw₀ (e i)).le, (Equiv.sum_comp e w₀).trans hw₁,
    fun f hf ↦ ?_⟩
  have hf_eq : f = ∑ k : Fin n, φ.repr ⟨f, hf⟩ k • (φ k : C(Ω, ℂ)) := by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congrArg Subtype.val (φ.sum_repr ⟨f, hf⟩).symm
  have hint_φ : ∀ k : Fin n,
      Integrable (fun z : Ω ↦ φ.repr ⟨f, hf⟩ k * (φ k : C(Ω, ℂ)) z) μ := fun k ↦ by
    have h1 : Integrable (fun z : Ω ↦ (φ k : C(Ω, ℂ)) z) μ := by
      simpa using integrable_mul_star_of_continuous_compact (μ := μ) (φ k : C(Ω, ℂ)) 1
    exact h1.const_mul _
  have hpt : ∀ z : Ω, f z = ∑ k : Fin n, φ.repr ⟨f, hf⟩ k * (φ k : C(Ω, ℂ)) z := fun z ↦ by
    simpa only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      using DFunLike.congr_fun hf_eq z
  conv_lhs => rw [funext hpt]
  rw [integral_finsetSum _ fun k _ ↦ hint_φ k]
  calc
    ∑ k : Fin n, ∫ z, φ.repr ⟨f, hf⟩ k * (φ k : C(Ω, ℂ)) z ∂μ
        = ∑ k : Fin n, φ.repr ⟨f, hf⟩ k * ∑ i : Fin (N₀ + 1), (w i : ℂ) * (φ k : C(Ω, ℂ)) (x i) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hb_quad k]
    _ = ∑ i : Fin (N₀ + 1), (w i : ℂ) *
          ∑ k : Fin n, φ.repr ⟨f, hf⟩ k * (φ k : C(Ω, ℂ)) (x i) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : Fin (N₀ + 1), (w i : ℂ) * f (x i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← hpt (x i)]

/-- **Exact even-$L_p$ Marcinkiewicz–Zygmund discretization for complex-valued subspaces**:
for any Borel probability measure `μ` on a compact space `Ω`, any `n`-dimensional complex subspace
`V ⊆ C(Ω, ℂ)`, and any even `p : ℕ`, there exist
`N₀ ≤ ((n + p / 2 - 1).choose (p / 2)) ^ 2`, nodes `x : Fin (N₀ + 1) → Ω`, and nonnegative weights
`w : Fin (N₀ + 1) → ℝ` summing to `1` such that
`∫ y, ‖f y‖ ^ p ∂μ = ∑ i, w i * ‖f (x i)‖ ^ p` for every `f ∈ V`. -/
theorem exists_exact_even_mz_complex (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℂ C(Ω, ℂ)) [FiniteDimensional ℂ V] {n : ℕ}
    (hV : Module.finrank ℂ V = n) {p : ℕ} (hp : Even p) :
    ∃ N₀ ≤ ((n + p / 2 - 1).choose (p / 2)) ^ 2,
      ∃ (x : Fin (N₀ + 1) → Ω) (w : Fin (N₀ + 1) → ℝ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ f ∈ V, ∫ y, ‖f y‖ ^ p ∂μ = ∑ i : Fin (N₀ + 1), w i * ‖f (x i)‖ ^ p := by
  rcases hp with ⟨q, rfl⟩
  rw [show (q + q) / 2 = q by omega]
  let b : Module.Basis (Fin n) ℂ V := Module.finBasisOfFinrankEq ℂ V hV
  let φ : Fin n → C(Ω, ℂ) := fun j ↦ b j
  let Wq : Submodule ℂ C(Ω, ℂ) :=
    Submodule.span ℂ (Set.range fun s : Sym (Fin n) q ↦ ((s : Multiset (Fin n)).map φ).prod)
  have hWq_fin : FiniteDimensional ℂ Wq := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hWq_dim : Module.finrank ℂ Wq ≤ (n + q - 1).choose q :=
    (finrank_span_range_le_card _).trans_eq (by rw [Sym.card_sym_eq_choose, Fintype.card_fin])
  obtain ⟨hN_le, N₀, hN₀, x, w, hw, hw_sum, hmz⟩ := exists_exact_l2_mz_of_subspace μ Wq rfl
  refine ⟨N₀, (hN₀.trans hN_le).trans (Nat.pow_le_pow_left hWq_dim 2), x, w, hw, hw_sum,
    fun f hf ↦ ?_⟩
  have hf_span : f ∈ Submodule.span ℂ (Set.range φ) := by
    let cf : Fin n → ℂ := b.repr ⟨f, hf⟩
    have hf_eq : f = ∑ j : Fin n, cf j • φ j := by
      simpa only [cf, φ, Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨f, hf⟩).symm
    rw [hf_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hnorm_pow : ∀ y : Ω, ‖(f ^ q) y‖ ^ 2 = ‖f y‖ ^ (q + q) := fun y ↦ by
    rw [ContinuousMap.pow_apply, norm_pow, ← pow_mul, ← two_mul, mul_comm]
  simpa only [hnorm_pow] using hmz (f ^ q) (pow_mem_span_sym_prod φ hf_span q)

/-- **Exact even-$L_p$ Marcinkiewicz–Zygmund discretization for real-valued subspaces**:
for any Borel probability measure `μ` on a compact space `Ω`, any `n`-dimensional real subspace
`V ⊆ C(Ω, ℝ)`, and any even `p : ℕ`, there exist `N₀ ≤ (n + p - 1).choose p`, nodes
`x : Fin (N₀ + 1) → Ω`, and nonnegative weights `w : Fin (N₀ + 1) → ℝ` summing to `1` such that
`∫ y, |f y| ^ p ∂μ = ∑ i, w i * |f (x i)| ^ p` for every `f ∈ V`. -/
theorem exists_exact_even_mz_real (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℝ C(Ω, ℝ)) [FiniteDimensional ℝ V] {n : ℕ}
    (hV : Module.finrank ℝ V = n) {p : ℕ} (hp : Even p) :
    ∃ N₀ ≤ (n + p - 1).choose p,
      ∃ (x : Fin (N₀ + 1) → Ω) (w : Fin (N₀ + 1) → ℝ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ f ∈ V, ∫ y, |f y| ^ p ∂μ = ∑ i : Fin (N₀ + 1), w i * |f (x i)| ^ p := by
  rcases hp with ⟨q, rfl⟩
  let liftC : C(Ω, ℝ) →+* C(Ω, ℂ) :=
    { toFun := fun g ↦ ⟨fun y ↦ (g y : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  let b : Module.Basis (Fin n) ℝ V := Module.finBasisOfFinrankEq ℝ V hV
  let φC : Fin n → C(Ω, ℂ) := fun j ↦ liftC (b j)
  let Wq : Submodule ℂ C(Ω, ℂ) :=
    Submodule.span ℂ (Set.range fun s : Sym (Fin n) q ↦ ((s : Multiset (Fin n)).map φC).prod)
  let Wp : Submodule ℂ C(Ω, ℂ) :=
    Submodule.span ℂ
      (Set.range fun t : Sym (Fin n) (q + q) ↦ ((t : Multiset (Fin n)).map φC).prod)
  have hWq_fin : FiniteDimensional ℂ Wq := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hWp_fin : FiniteDimensional ℂ Wp := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hstar_φC : ∀ j : Fin n, star (φC j) = φC j := fun j ↦ by ext y; simp [φC, liftC]
  have hstar_prod : ∀ m : Multiset (Fin n), star (m.map φC).prod = (m.map φC).prod := fun m ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, star_mul', hstar_φC, ih, mul_comm]
  have hpair_le :
      Submodule.span ℂ {h : C(Ω, ℂ) | ∃ f ∈ Wq, ∃ g ∈ Wq, h = f * star g} ≤ Wp := by
    rw [Submodule.span_le]
    rintro h ⟨f, hf, g, hg, rfl⟩
    change f * star g ∈ Wp
    induction hf using Submodule.span_induction with
    | mem f₀ hf₀ =>
      rcases hf₀ with ⟨s₁, rfl⟩
      induction hg using Submodule.span_induction with
      | mem g₀ hg₀ =>
        rcases hg₀ with ⟨s₂, rfl⟩
        rw [hstar_prod]
        refine Submodule.subset_span ⟨s₁.append s₂, ?_⟩
        change ((s₁.append s₂ : Multiset (Fin n)).map φC).prod =
          ((s₁ : Multiset (Fin n)).map φC).prod * ((s₂ : Multiset (Fin n)).map φC).prod
        rw [Sym.coe_append, Multiset.map_add, Multiset.prod_add]
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ => rw [star_add, mul_add]; exact add_mem ih₁ ih₂
      | smul c g₁ _ ih =>
        have hsm : ((s₁ : Multiset (Fin n)).map φC).prod * star (c • g₁) =
            star c • (((s₁ : Multiset (Fin n)).map φC).prod * star g₁) := by ext y; simp
        rw [hsm]; exact Submodule.smul_mem _ (star c) ih
    | zero => simp
    | add f₁ f₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
    | smul c f₁ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  have hWp_dim : Module.finrank ℂ Wp ≤ (n + (q + q) - 1).choose (q + q) :=
    (finrank_span_range_le_card _).trans_eq (by rw [Sym.card_sym_eq_choose, Fintype.card_fin])
  obtain ⟨-, N₀, hN₀, x, w, hw, hw_sum, hmz⟩ := exists_exact_l2_mz_of_subspace μ Wq rfl
  refine ⟨N₀, (hN₀.trans (Submodule.finrank_mono hpair_le)).trans hWp_dim, x, w, hw, hw_sum,
    fun f hf ↦ ?_⟩
  have hfC_span : liftC f ∈ Submodule.span ℂ (Set.range φC) := by
    have hf_eq : f = ∑ j : Fin n, b.repr ⟨f, hf⟩ j • (b j : C(Ω, ℝ)) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨f, hf⟩).symm
    have hfC_eq : liftC f = ∑ j : Fin n, (b.repr ⟨f, hf⟩ j : ℂ) • φC j := by
      ext y
      have hy := DFunLike.congr_fun hf_eq y
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul] at hy ⊢
      simp [φC, liftC, hy]
    rw [hfC_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hnorm_pow : ∀ y : Ω, ‖(liftC f ^ q) y‖ ^ 2 = |f y| ^ (q + q) := fun y ↦ by
    rw [ContinuousMap.pow_apply, norm_pow, ← pow_mul, ← two_mul, mul_comm]; simp [liftC]
  simpa only [hnorm_pow] using hmz (liftC f ^ q) (pow_mem_span_sym_prod φC hfC_span q)

end CompactProbabilityMZ

/-! ### Finite-domain counterexample to the unadjusted complex even-$L_p$ bound -/

section EvenMZCounterexample

private def counterexamplePts : Fin 16 → ℤ × ℤ :=
  ![(1, 0), (-2, -2), (1, -2), (2, -2), (1, -1), (-1, 2), (2, 2), (0, 1),
    (-1, 0), (-2, 1), (-1, -2), (1, 2), (-2, -1), (0, 2), (0, -2), (-2, 2)]

private def counterexampleCoeffs : Fin 16 → ℤ × ℤ :=
  ![(1, 1), (-1, -1), (-2, -2), (2, 2), (2, 1), (-2, -1), (2, -1), (1, 0),
    (-2, 2), (0, 0), (0, -2), (2, 0), (-2, 0), (2, -2), (-2, 1), (1, -2)]

private def counterexampleIntMatrix : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun r s ↦
    ((1 + (counterexampleCoeffs r).1 * (counterexamplePts s).1 -
        (counterexampleCoeffs r).2 * (counterexamplePts s).2) ^ 2 +
      ((counterexampleCoeffs r).1 * (counterexamplePts s).2 +
        (counterexampleCoeffs r).2 * (counterexamplePts s).1) ^ 2) ^ 3

private def counterexampleInvMod5 : Matrix (Fin 16) (Fin 16) (ZMod 5) :=
  Matrix.of ![
    ![4, 2, 3, 2, 0, 2, 4, 2, 2, 0, 2, 4, 0, 4, 4, 0],
    ![4, 3, 4, 0, 2, 4, 2, 2, 1, 0, 1, 4, 2, 4, 0, 3],
    ![2, 3, 1, 3, 3, 1, 3, 4, 4, 0, 2, 0, 4, 3, 0, 1],
    ![4, 0, 2, 2, 3, 0, 1, 4, 0, 3, 4, 2, 2, 4, 1, 3],
    ![1, 3, 2, 2, 3, 2, 4, 4, 3, 2, 3, 4, 3, 0, 0, 0],
    ![3, 3, 2, 4, 4, 1, 3, 2, 4, 0, 3, 1, 0, 1, 1, 2],
    ![4, 0, 1, 0, 4, 1, 4, 0, 1, 1, 4, 2, 3, 3, 0, 2],
    ![2, 0, 3, 3, 0, 0, 2, 3, 0, 1, 2, 3, 3, 3, 0, 0],
    ![1, 0, 4, 0, 0, 2, 1, 2, 0, 2, 1, 4, 2, 0, 2, 0],
    ![4, 2, 3, 4, 1, 1, 1, 3, 0, 3, 1, 0, 2, 3, 0, 2],
    ![1, 3, 1, 2, 1, 0, 1, 0, 3, 0, 0, 3, 0, 1, 1, 3],
    ![2, 3, 0, 0, 3, 4, 2, 3, 1, 0, 1, 0, 0, 1, 1, 4],
    ![2, 0, 0, 4, 2, 1, 3, 0, 4, 0, 3, 2, 4, 2, 4, 3],
    ![1, 2, 4, 4, 4, 0, 2, 3, 0, 2, 2, 1, 0, 1, 0, 0],
    ![2, 1, 0, 0, 3, 1, 3, 4, 2, 1, 3, 0, 0, 1, 4, 0],
    ![3, 0, 0, 0, 2, 0, 4, 4, 0, 1, 3, 0, 0, 4, 2, 2]
  ]

private lemma det_counterexampleIntMatrix_ne_zero : counterexampleIntMatrix.det ≠ 0 := by
  let A5 : Matrix (Fin 16) (Fin 16) (ZMod 5) :=
    (Int.castRingHom (ZMod 5)).mapMatrix counterexampleIntMatrix
  have hBA5 : counterexampleInvMod5 * A5 = 1 := by
    ext i j; revert j; fin_cases i <;> decide
  have hdet5 : counterexampleInvMod5.det * A5.det = 1 := by
    rw [← Matrix.det_mul, hBA5, Matrix.det_one]
  have h10 : (0 : ZMod 5) ≠ 1 := by decide
  intro hdet0
  have hmap : A5.det = (counterexampleIntMatrix.det : ZMod 5) :=
    ((Int.castRingHom (ZMod 5)).map_det counterexampleIntMatrix).symm
  rw [hmap, hdet0, Int.cast_zero, mul_zero] at hdet5
  exact h10 hdet5

/-- **Counterexample to the unadjusted complex bound in even-$L_p$ discretization**:
on the compact discrete space `Fin 16` with uniform probability measure
`μ = (16⁻¹ : ℝ≥0∞) • ∑ s : Fin 16, Measure.dirac s`, there exists a `2`-dimensional complex
subspace `V ⊆ C(Fin 16, ℂ)` such that at even exponent `p = 6`, for **every**
`N ≤ 2 * (2 + 6 - 1).choose 6` (`= 14`), **every** node tuple `x : Fin (N + 1) → Fin 16`, and
**every** weight vector `w : Fin (N + 1) → ℝ`, some `f ∈ V` violates
`∫ y, ‖f y‖ ^ 6 ∂μ = ∑ i, w i * ‖f (x i)‖ ^ 6`. -/
theorem exists_counterexample_even_mz_complex :
    let μ : Measure (Fin 16) := (16⁻¹ : ℝ≥0∞) • ∑ s : Fin 16, Measure.dirac s
    IsProbabilityMeasure μ ∧
      ∃ V : Submodule ℂ C(Fin 16, ℂ),
        FiniteDimensional ℂ V ∧
        Module.finrank ℂ V = 2 ∧
        Even 6 ∧
        ∀ N ≤ 2 * (2 + 6 - 1).choose 6,
          ∀ (x : Fin (N + 1) → Fin 16) (w : Fin (N + 1) → ℝ),
            ∃ f ∈ V, ∫ y, ‖f y‖ ^ 6 ∂μ ≠ ∑ i : Fin (N + 1), w i * ‖f (x i)‖ ^ 6 := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let z : C(Fin 16, ℂ) :=
    ⟨fun s ↦ ((counterexamplePts s).1 : ℂ) + ((counterexamplePts s).2 : ℂ) * Complex.I,
      continuous_of_discreteTopology⟩
  let gen : Fin 2 → C(Fin 16, ℂ) := ![(1 : C(Fin 16, ℂ)), z]
  have hlin : LinearIndependent ℂ gen := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := DFunLike.congr_fun hc 0
    have h8 := DFunLike.congr_fun hc 8
    simp only [Fin.sum_univ_two, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.zero_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, gen,
      Matrix.cons_val_zero, Matrix.cons_val_one, z, ContinuousMap.coe_mk,
      counterexamplePts] at h0 h8
    norm_num at h0 h8
    have hc0 : c 0 = 0 := by linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h8
    have hc1 : c 1 = 0 := by linear_combination (1 / 2 : ℂ) * h0 - (1 / 2 : ℂ) * h8
    fin_cases i
    · exact hc0
    · exact hc1
  let V : Submodule ℂ C(Fin 16, ℂ) := Submodule.span ℂ (Set.range gen)
  have hfin : FiniteDimensional ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hdim : Module.finrank ℂ V = 2 := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
  refine ⟨hprob, V, hfin, hdim, ⟨3, rfl⟩, fun N hN x w ↦ ?_⟩
  by_contra hall
  push Not at hall
  have hN14 : N ≤ 14 := by
    have hchoose : 2 * (2 + 6 - 1).choose 6 = 14 := by decide
    omega
  have hmiss : ∃ s₀ : Fin 16, ∀ i : Fin (N + 1), x i ≠ s₀ := by
    by_contra hsurj
    push Not at hsurj
    have himg : (Finset.univ : Finset (Fin (N + 1))).image x = Finset.univ := by
      ext s; simp [hsurj s]
    have hcard := Finset.card_image_le (f := x) (s := Finset.univ)
    rw [himg, Finset.card_fin, Finset.card_fin] at hcard
    omega
  rcases hmiss with ⟨s₀, hs₀⟩
  let AR : Matrix (Fin 16) (Fin 16) ℝ := (Int.castRingHom ℝ).mapMatrix counterexampleIntMatrix
  have hAR_det : AR.det ≠ 0 := by
    rw [← (Int.castRingHom ℝ).map_det counterexampleIntMatrix]
    exact Int.cast_ne_zero.mpr det_counterexampleIntMatrix_ne_zero
  let u : Fin 16 → ℝ :=
    fun s ↦ (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ x i = s), w i) - (1 / 16 : ℝ)
  have hu_ne : u s₀ ≠ 0 := by
    have hfilt : (Finset.univ.filter fun i : Fin (N + 1) ↦ x i = s₀) = ∅ := by
      ext i; simp [hs₀ i]
    simp only [u, hfilt, Finset.sum_empty, zero_sub]; norm_num
  have hAu : AR *ᵥ u = 0 := by
    funext r
    let cr : ℂ := ((counterexampleCoeffs r).1 : ℂ) + ((counterexampleCoeffs r).2 : ℂ) * Complex.I
    let fr : C(Fin 16, ℂ) := 1 + cr • z
    have hfr_mem : fr ∈ V :=
      V.add_mem (Submodule.subset_span ⟨0, rfl⟩) (V.smul_mem cr (Submodule.subset_span ⟨1, rfl⟩))
    have hval : ∀ s : Fin 16, ‖fr s‖ ^ 6 = AR r s := fun s ↦ by
      have hre_im : fr s =
          (((1 + (counterexampleCoeffs r).1 * (counterexamplePts s).1 -
              (counterexampleCoeffs r).2 * (counterexamplePts s).2 : ℤ) : ℝ) : ℂ) +
            ((((counterexampleCoeffs r).1 * (counterexamplePts s).2 +
              (counterexampleCoeffs r).2 * (counterexamplePts s).1 : ℤ) : ℝ) : ℂ) * Complex.I := by
        simp only [fr, cr, z, ContinuousMap.add_apply, ContinuousMap.one_apply,
          ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      have hsq : ‖fr s‖ ^ 2 =
          ((1 + (counterexampleCoeffs r).1 * (counterexamplePts s).1 -
              (counterexampleCoeffs r).2 * (counterexamplePts s).2 : ℤ) : ℝ) ^ 2 +
            (((counterexampleCoeffs r).1 * (counterexamplePts s).2 +
              (counterexampleCoeffs r).2 * (counterexamplePts s).1 : ℤ) : ℝ) ^ 2 := by
        rw [hre_im, Complex.sq_norm, Complex.normSq_add_mul_I]
      rw [show ‖fr s‖ ^ 6 = (‖fr s‖ ^ 2) ^ 3 by ring, hsq]
      change _ = ((counterexampleIntMatrix r s : ℤ) : ℝ)
      simp only [counterexampleIntMatrix, Matrix.of_apply]; push_cast; rfl
    have hint_fr : ∫ y, ‖fr y‖ ^ 6 ∂μ = (1 / 16 : ℝ) * ∑ s : Fin 16, AR r s := by
      let g : Fin 16 → ℝ := fun y ↦ ‖fr y‖ ^ 6
      have hg_sm : StronglyMeasurable g :=
        (continuous_of_discreteTopology (f := g)).stronglyMeasurable
      change ∫ y, g y ∂((16⁻¹ : ℝ≥0∞) • ∑ s : Fin 16, Measure.dirac s) = _
      rw [integral_smul_measure,
        integral_finsetSum_measure fun s _ ↦ integrable_dirac' hg_sm (by simp),
        show (16⁻¹ : ℝ≥0∞).toReal = 1 / 16 by rw [ENNReal.toReal_inv]; norm_num, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ (integral_dirac' g s hg_sm).trans (hval s)
    have hsum_fr : ∑ i : Fin (N + 1), w i * ‖fr (x i)‖ ^ 6 =
        ∑ s : Fin 16,
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ x i = s), w i) * AR r s := by
      simp_rw [hval]
      rw [← Finset.sum_fiberwise_of_maps_to (g := x) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    have heq := hall fr hfr_mem
    rw [hint_fr, hsum_fr] at heq
    change ∑ s : Fin 16, AR r s * u s = 0
    have hdiff : ∑ s : Fin 16, AR r s * u s =
        (∑ s : Fin 16,
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ x i = s), w i) * AR r s) -
          (1 / 16 : ℝ) * ∑ s : Fin 16, AR r s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [u]; ring
    linarith
  have hu0 : u = 0 := by
    have hinv : AR⁻¹ * AR = 1 := Matrix.nonsing_inv_mul AR (isUnit_iff_ne_zero.mpr hAR_det)
    calc
      u = (1 : Matrix (Fin 16) (Fin 16) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (AR⁻¹ * AR) *ᵥ u := by rw [hinv]
      _ = AR⁻¹ *ᵥ (AR *ᵥ u) := (Matrix.mulVec_mulVec u AR⁻¹ AR).symm
      _ = 0 := by rw [hAu, Matrix.mulVec_zero]
  exact hu_ne (congrFun hu0 s₀)

end EvenMZCounterexample

end Papers.arxiv_2412_02489
