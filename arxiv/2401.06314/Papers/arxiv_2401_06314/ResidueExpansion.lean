module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei
   Wang, "$p$-adic rational maps having empty Fatou set", arXiv:2401.06314,
   https://arxiv.org/abs/2401.06314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06314.LocalFieldNorm
public import TauCeti.NumberTheory.LocalField.Teichmuller

/-!
# Unique $\pi$-Adic Expansions and Teichmüller Roots of Unity

This module establishes the unique $\pi$-adic series expansion of elements of $\mathcal{O}_K$ and
$K$ with respect to any complete set of residue-coset representatives, together with the existence,
cardinality, and residue-ball uniqueness of $(p^f - 1)$-th roots of unity in $\mathcal{O}_K$.

## Main declarations

- `Papers.arxiv_2401_06314.existsUnique_piAdic_expansion_integerRing`,
  `Papers.arxiv_2401_06314.exists_piAdic_expansion`,
  `Papers.arxiv_2401_06314.existsUnique_piAdic_expansion_of_ne_zero`: existence and uniqueness of
  $\pi$-adic series expansions on $\mathcal{O}_K$, $K$, and $K \setminus \{0\}$.
- `Papers.arxiv_2401_06314.padicAbs_eq_one_of_pow_prime_pow_sub_one`,
  `Papers.arxiv_2401_06314.mem_integerRing_of_pow_prime_pow_sub_one`: every $(p^f - 1)$-th root
  of unity in $K$ has absolute value $1$ and lies in $\mathcal{O}_K$.
- `Papers.arxiv_2401_06314.lemma_2_1_roots_of_unity`,
  `Papers.arxiv_2401_06314.lemma_2_1_unique_root_in_ball`,
  `Papers.arxiv_2401_06314.lemma_2_1`: $(p^f - 1)$-th roots of unity in $\mathcal{O}_K$ and
  unique lifting on $\mathcal{O}_K \setminus \mathfrak{m}_K$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.06314`), Section 2:
- Unique $\pi$-adic expansion (`\label{piadic}`, `main.tex:151-158`):
  `existsUnique_piAdic_expansion_integerRing`, `exists_piAdic_expansion`,
  `existsUnique_piAdic_expansion_of_ne_zero`.
- Lemma 2.1 (`main.tex:162-163`): `padicAbs_eq_one_of_pow_prime_pow_sub_one`,
  `mem_integerRing_of_pow_prime_pow_sub_one`, `lemma_2_1_roots_of_unity`,
  `lemma_2_1_unique_root_in_ball`, `lemma_2_1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06314

open IsLocalRing ValuativeRel IsNonarchimedeanLocalField

section PiAdicExpansion

private noncomputable def piAdicStep {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (rep : 𝓀[K] → 𝒪[K]) (hrep : ∀ r : 𝓀[K], residue 𝒪[K] (rep r) = r)
    (x : 𝒪[K]) : 𝒪[K] := by
  classical
  have hmem : x - rep (residue 𝒪[K] x) ∈ Ideal.span {ϖ} := by
    rw [← hϖ.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub, hrep, sub_self]
  exact Classical.choose (Ideal.mem_span_singleton.mp hmem)

private lemma piAdicStep_spec {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (rep : 𝓀[K] → 𝒪[K]) (hrep : ∀ r : 𝓀[K], residue 𝒪[K] (rep r) = r)
    (x : 𝒪[K]) :
    x = rep (residue 𝒪[K] x) + ϖ * piAdicStep hϖ rep hrep x := by
  classical
  have hmem : x - rep (residue 𝒪[K] x) ∈ Ideal.span {ϖ} := by
    rw [← hϖ.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub, hrep, sub_self]
  have hspec := Classical.choose_spec (Ideal.mem_span_singleton.mp hmem)
  change x = rep (residue 𝒪[K] x) + ϖ * Classical.choose (Ideal.mem_span_singleton.mp hmem)
  linear_combination hspec

private lemma tendsto_spectralNormedField_iff {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [TauCeti.FinitePadicExtension K p] {α : Type*} {f : α → K} {l : Filter α} {y : K} :
    @Filter.Tendsto α K f l
      (@nhds K (spectralNormedField p K).toUniformSpace.toTopologicalSpace y) ↔
      Filter.Tendsto f l (nhds y) := by
  rw [spectralNormedField_topology_eq p K]

private lemma piAdic_tendsto_unique (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [TauCeti.FinitePadicExtension K p] {π : Kˣ} (hπ : TauCeti.IsUniformizer K π)
    (rep : 𝓀[K] → 𝒪[K]) (hrep : ∀ r : 𝓀[K], residue 𝒪[K] (rep r) = r) {y : K}
    {a b : ℕ → 𝓀[K]}
    (ha : Filter.Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((rep (a i) : 𝒪[K]) : K) * (π : K) ^ i)
      Filter.atTop (nhds y))
    (hb : Filter.Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((rep (b i) : 𝒪[K]) : K) * (π : K) ^ i)
      Filter.atTop (nhds y)) :
    b = a := by
  classical
  obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_uniformizer_pos_lt_one (p := p) hπ
  by_contra hne
  have hex : ∃ n : ℕ, b n ≠ a n := by
    by_contra! hall
    exact hne (funext hall)
  let N : ℕ := Nat.find hex
  have hN_ne : b N ≠ a N := Nat.find_spec hex
  have hN_lt : ∀ i < N, b i = a i := fun i hi ↦ not_ne_iff.mp (Nat.find_min hex hi)
  have hrep_unit : padicAbs p K (((rep (b N) : 𝒪[K]) : K) - ((rep (a N) : 𝒪[K]) : K)) = 1 := by
    have hle1 : padicAbs p K (((rep (b N) : 𝒪[K]) : K) - ((rep (a N) : 𝒪[K]) : K)) ≤ 1 :=
      (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (rep (b N) - rep (a N)).2
    have hnot_lt : ¬ padicAbs p K (((rep (b N) : 𝒪[K]) : K) - ((rep (a N) : 𝒪[K]) : K)) < 1 := by
      rw [show ((rep (b N) : 𝒪[K]) : K) - ((rep (a N) : 𝒪[K]) : K) =
          ((rep (b N) - rep (a N) : 𝒪[K]) : K) from rfl,
        ← mem_maximalIdeal_iff_padicAbs_lt_one (p := p), ← residue_eq_zero_iff,
        map_sub, hrep, hrep, sub_eq_zero]
      exact hN_ne
    exact le_antisymm hle1 (le_of_not_gt hnot_lt)
  have hdiff0 : Filter.Tendsto
      (fun M : ℕ ↦ (∑ i ∈ Finset.range M, ((rep (b i) : 𝒪[K]) : K) * (π : K) ^ i) -
        ∑ i ∈ Finset.range M, ((rep (a i) : 𝒪[K]) : K) * (π : K) ^ i)
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using hb.sub ha
  have hdiff_tend := (tendsto_spectralNormedField_iff (p := p)).mpr hdiff0
  have hball := hdiff_tend.eventually
    (@Metric.ball_mem_nhds K (spectralNormedField p K).toPseudoMetricSpace 0
      (padicAbs p K (π : K) ^ N) (pow_pos hπ_pos N))
  rw [Filter.eventually_atTop] at hball
  obtain ⟨M₀, hM₀⟩ := hball
  let M : ℕ := max M₀ (N + 1)
  have hM_lt : padicAbs p K
      ((∑ i ∈ Finset.range M, ((rep (b i) : 𝒪[K]) : K) * (π : K) ^ i) -
        ∑ i ∈ Finset.range M, ((rep (a i) : 𝒪[K]) : K) * (π : K) ^ i) <
      padicAbs p K (π : K) ^ N := by
    let _instNF : NormedField K := spectralNormedField p K
    have hM_ball := hM₀ M (le_max_left _ _)
    rw [dist_zero_right] at hM_ball
    exact hM_ball
  have hNM : N + 1 ≤ M := le_max_right M₀ (N + 1)
  let term : ℕ → K := fun i ↦
    (((rep (b i) : 𝒪[K]) : K) - ((rep (a i) : 𝒪[K]) : K)) * (π : K) ^ i
  have hsum_eq : (∑ i ∈ Finset.range M, ((rep (b i) : 𝒪[K]) : K) * (π : K) ^ i) -
      ∑ i ∈ Finset.range M, ((rep (a i) : 𝒪[K]) : K) * (π : K) ^ i =
      term N + ∑ k ∈ Finset.range (M - (N + 1)), term (N + 1 + k) := by
    rw [← Finset.sum_sub_distrib]
    have hcongr : ∀ i, ((rep (b i) : 𝒪[K]) : K) * (π : K) ^ i -
        ((rep (a i) : 𝒪[K]) : K) * (π : K) ^ i = term i := fun i ↦ (sub_mul _ _ _).symm
    simp only [hcongr]
    have hsplit1 : M = (N + 1) + (M - (N + 1)) := (Nat.add_sub_cancel' hNM).symm
    conv_lhs => rw [hsplit1, Finset.sum_range_add, Finset.sum_range_succ]
    have hpre0 : ∑ i ∈ Finset.range N, term i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [term, hN_lt i (Finset.mem_range.mp hi)]
    rw [hpre0, zero_add]
  have htermN_abs : padicAbs p K (term N) = padicAbs p K (π : K) ^ N := by
    rw [padicAbs_mul, hrep_unit, one_mul, padicAbs_pow]
  have htail_lt : padicAbs p K (∑ k ∈ Finset.range (M - (N + 1)), term (N + 1 + k)) <
      padicAbs p K (term N) := by
    rw [htermN_abs]
    refine (padicAbs_sum_le (p := p) _ _ (pow_nonneg hπ_pos.le (N + 1)) fun k _ ↦ ?_).trans_lt
      (by rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hπ_pos N) hπ_lt)
    dsimp [term]
    rw [padicAbs_mul, padicAbs_pow]
    have hcoef_le : padicAbs p K
        (((rep (b (N + 1 + k)) : 𝒪[K]) : K) - ((rep (a (N + 1 + k)) : 𝒪[K]) : K)) ≤ 1 :=
      (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp
        (rep (b (N + 1 + k)) - rep (a (N + 1 + k))).2
    calc padicAbs p K (((rep (b (N + 1 + k)) : 𝒪[K]) : K) -
            ((rep (a (N + 1 + k)) : 𝒪[K]) : K)) * padicAbs p K (π : K) ^ (N + 1 + k)
        ≤ 1 * padicAbs p K (π : K) ^ (N + 1 + k) :=
          mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg hπ_pos.le _)
      _ = padicAbs p K (π : K) ^ (N + 1 + k) := one_mul _
      _ ≤ padicAbs p K (π : K) ^ (N + 1) :=
          pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (Nat.le_add_right _ _)
  rw [hsum_eq, padicAbs_add_eq_left_of_lt (p := p) htail_lt, htermN_abs] at hM_lt
  exact lt_irrefl _ hM_lt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- Unique $\pi$-adic expansion in $\mathcal{O}_K$: given any uniformizer $\pi \in K^\times$ and
complete coset-representative lift `rep : 𝓀[K] → 𝒪[K]` with `residue 𝒪[K] (rep r) = r`, every
$x \in \mathcal{O}_K$ has a unique sequence $a : \mathbb{N} \to \kappa_K$ whose partial sums
$\sum_{i=0}^{N-1} \mathrm{rep}(a_i)\,\pi^i$ converge to $x$ in $K$, with remainder bounded by
$|\pi|_p^N$ at every truncation depth $N$. -/
theorem existsUnique_piAdic_expansion_integerRing {π : Kˣ} (hπ : TauCeti.IsUniformizer K π)
    (rep : 𝓀[K] → 𝒪[K]) (hrep : ∀ r : 𝓀[K], residue 𝒪[K] (rep r) = r) (x : 𝒪[K]) :
    ∃! a : ℕ → 𝓀[K],
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((rep (a i) : 𝒪[K]) : K) * (π : K) ^ i)
        Filter.atTop (nhds (x : K)) ∧
      ∀ N : ℕ, padicAbs p K
        ((x : K) - ∑ i ∈ Finset.range N, ((rep (a i) : 𝒪[K]) : K) * (π : K) ^ i) ≤
        padicAbs p K (π : K) ^ N := by
  classical
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_uniformizer_pos_lt_one (p := p) hπ
  let remSeq : ℕ → 𝒪[K] := fun i ↦ (piAdicStep hϖ rep hrep)^[i] x
  let a₀ : ℕ → 𝓀[K] := fun i ↦ residue 𝒪[K] (remSeq i)
  have hrem_decomp : ∀ N : ℕ,
      (x : K) - ∑ i ∈ Finset.range N, ((rep (a₀ i) : 𝒪[K]) : K) * (π : K) ^ i =
        (remSeq N : K) * (π : K) ^ N := by
    intro N
    induction N with
    | zero => simp [remSeq]
    | succ N ih =>
      have hstep : remSeq N = rep (a₀ N) + ϖ * remSeq (N + 1) := by
        simpa only [remSeq, a₀, Function.iterate_succ_apply'] using
          piAdicStep_spec hϖ rep hrep (remSeq N)
      have hstepK : (remSeq N : K) =
          ((rep (a₀ N) : 𝒪[K]) : K) + (π : K) * (remSeq (N + 1) : K) := by
        have hc := congrArg (Subtype.val : 𝒪[K] → K) hstep
        simpa only [Subring.coe_add, MulMemClass.coe_mul, hϖπ] using hc
      rw [Finset.sum_range_succ, ← sub_sub, ih, hstepK]
      ring
  have ha₀_rem : ∀ N : ℕ, padicAbs p K
      ((x : K) - ∑ i ∈ Finset.range N, ((rep (a₀ i) : 𝒪[K]) : K) * (π : K) ^ i) ≤
      padicAbs p K (π : K) ^ N := fun N ↦ by
    rw [hrem_decomp N, padicAbs_mul, padicAbs_pow]
    have hrem_le : padicAbs p K (remSeq N : K) ≤ 1 :=
      (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (remSeq N).2
    calc padicAbs p K (remSeq N : K) * padicAbs p K (π : K) ^ N
        ≤ 1 * padicAbs p K (π : K) ^ N :=
          mul_le_mul_of_nonneg_right hrem_le (pow_nonneg hπ_pos.le N)
      _ = padicAbs p K (π : K) ^ N := one_mul _
  have ha₀_tend : Filter.Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((rep (a₀ i) : 𝒪[K]) : K) * (π : K) ^ i)
      Filter.atTop (nhds (x : K)) := by
    rw [← tendsto_spectralNormedField_iff (p := p)]
    let _instNF : NormedField K := spectralNormedField p K
    refine (@Metric.tendsto_nhds K ℕ _instNF.toPseudoMetricSpace _ _ _).mpr fun ε hε ↦ ?_
    rw [Filter.eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε hπ_lt
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact (ha₀_rem N).trans_lt ((pow_le_pow_of_le_one hπ_pos.le hπ_lt.le hN).trans_lt hN₀)
  exact ⟨a₀, ⟨ha₀_tend, ha₀_rem⟩, fun b hb ↦ piAdic_tendsto_unique p hπ rep hrep ha₀_tend hb.1⟩

/-- Unique $\pi$-adic Laurent expansion in $K$: for any uniformizer $\pi \in K^\times$, complete
coset-representative lift `rep : 𝓀[K] → 𝒪[K]`, and $x \in K$, there exists $i_0 \in \mathbb{Z}$
such that $|x|_p \le |\pi|_p^{i_0}$, and for each such $i_0$ there is a unique sequence
$a : \mathbb{N} \to \kappa_K$ whose partial sums
$\sum_{n=0}^{N-1} \mathrm{rep}(a_n)\,\pi^{i_0 + n}$ converge to $x$ in $K$. -/
theorem exists_piAdic_expansion {π : Kˣ} (hπ : TauCeti.IsUniformizer K π)
    (rep : 𝓀[K] → 𝒪[K]) (hrep : ∀ r : 𝓀[K], residue 𝒪[K] (rep r) = r) (x : K) :
    (∃ i₀ : ℤ, padicAbs p K x ≤ padicAbs p K (π : K) ^ i₀) ∧
      ∀ i₀ : ℤ, padicAbs p K x ≤ padicAbs p K (π : K) ^ i₀ →
        ∃! a : ℕ → 𝓀[K],
          Filter.Tendsto
            (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
              ((rep (a n) : 𝒪[K]) : K) * (π : K) ^ (i₀ + (n : ℤ)))
            Filter.atTop (nhds x) := by
  obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_uniformizer_pos_lt_one (p := p) hπ
  refine ⟨?_, fun i₀ hi₀ ↦ ?_⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    · have hinv_gt : 1 < (padicAbs p K (π : K))⁻¹ := (one_lt_inv₀ hπ_pos).mpr hπ_lt
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (padicAbs p K x) hinv_gt
      refine ⟨-(k : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact hk.le
  · have hπ_zpow_pos : 0 < padicAbs p K (π : K) ^ i₀ := zpow_pos hπ_pos i₀
    have hπ_zpow_ne : (π : K) ^ i₀ ≠ 0 := zpow_ne_zero i₀ π.ne_zero
    have hy_mem : x * ((π : K) ^ i₀)⁻¹ ∈ 𝒪[K] := by
      rw [mem_integerRing_iff_padicAbs_le_one (p := p), padicAbs_mul, padicAbs_inv, padicAbs_zpow,
        ← div_eq_mul_inv]
      exact (div_le_one hπ_zpow_pos).mpr hi₀
    obtain ⟨a₀, ⟨ha₀, _⟩, _⟩ := existsUnique_piAdic_expansion_integerRing (p := p) hπ rep hrep
      ⟨x * ((π : K) ^ i₀)⁻¹, hy_mem⟩
    have hterm_mul : ∀ (a : ℕ → 𝓀[K]) (N : ℕ),
        (∑ n ∈ Finset.range N, ((rep (a n) : 𝒪[K]) : K) * (π : K) ^ n) * (π : K) ^ i₀ =
          ∑ n ∈ Finset.range N, ((rep (a n) : 𝒪[K]) : K) * (π : K) ^ (i₀ + (n : ℤ)) := fun a N ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_assoc, zpow_add₀ π.ne_zero, zpow_natCast, mul_comm ((π : K) ^ n)]
    refine ⟨a₀, ?_, fun b hb ↦ ?_⟩
    · have hmul := ha₀.mul_const ((π : K) ^ i₀)
      simpa only [hterm_mul, inv_mul_cancel_right₀ hπ_zpow_ne] using hmul
    · have hmul := hb.mul_const (((π : K) ^ i₀)⁻¹)
      have hterm_inv : ∀ N : ℕ,
          (∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ (i₀ + (n : ℤ))) *
            ((π : K) ^ i₀)⁻¹ =
          ∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ n := fun N ↦ by
        rw [← hterm_mul b N, mul_inv_cancel_right₀ hπ_zpow_ne]
      have hb0 : Filter.Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ n)
          Filter.atTop (nhds (x * ((π : K) ^ i₀)⁻¹)) := by
        simpa only [hterm_inv] using hmul
      exact piAdic_tendsto_unique p hπ rep hrep ha₀ hb0

/-- Canonical leading-term $\pi$-adic Laurent expansion for nonzero $x \in K$: given any
uniformizer $\pi \in K^\times$ and complete coset-representative lift `rep : 𝓀[K] → 𝒪[K]` with
`residue 𝒪[K] (rep r) = r`, every $x \ne 0$ in $K$ admits a unique pair
$(i_0, a) \in \mathbb{Z} \times (\mathbb{N} \to \kappa_K)$ with $a_0 \ne 0$ whose partial sums
$\sum_{n=0}^{N-1} \mathrm{rep}(a_n)\,\pi^{i_0 + n}$ converge to $x$ in $K$, and any such leading
index $i_0$ satisfies $|x|_p = |\pi|_p^{i_0}$. -/
theorem existsUnique_piAdic_expansion_of_ne_zero {π : Kˣ} (hπ : TauCeti.IsUniformizer K π)
    (rep : 𝓀[K] → 𝒪[K]) (hrep : ∀ r : 𝓀[K], residue 𝒪[K] (rep r) = r) {x : K} (hx : x ≠ 0) :
    (∃! pair : ℤ × (ℕ → 𝓀[K]),
      pair.2 0 ≠ 0 ∧
        Filter.Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
            ((rep (pair.2 n) : 𝒪[K]) : K) * (π : K) ^ (pair.1 + (n : ℤ)))
          Filter.atTop (nhds x)) ∧
      ∀ (i₀ : ℤ) (a : ℕ → 𝓀[K]), a 0 ≠ 0 →
        Filter.Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
            ((rep (a n) : 𝒪[K]) : K) * (π : K) ^ (i₀ + (n : ℤ)))
          Filter.atTop (nhds x) →
        padicAbs p K x = padicAbs p K (π : K) ^ i₀ := by
  classical
  obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_uniformizer_pos_lt_one (p := p) hπ
  have hπ_zpow_ne : ∀ j : ℤ, (π : K) ^ j ≠ 0 := fun j ↦ zpow_ne_zero j π.ne_zero
  have hterm_inv : ∀ (j : ℤ) (b : ℕ → 𝓀[K]) (N : ℕ),
      (∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ (j + (n : ℤ))) *
        ((π : K) ^ j)⁻¹ =
      ∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ n := fun j b N ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, zpow_add₀ π.ne_zero, zpow_natCast, mul_comm ((π : K) ^ j),
      mul_inv_cancel_right₀ (hπ_zpow_ne j)]
  have hlead_abs : ∀ (j₀ : ℤ) (b : ℕ → 𝓀[K]), b 0 ≠ 0 →
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ (j₀ + (n : ℤ)))
        Filter.atTop (nhds x) →
      padicAbs p K x = padicAbs p K (π : K) ^ j₀ := by
    intro j₀ b hb0_ne hb_tend
    have hb_int : Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ n)
        Filter.atTop (nhds (x * ((π : K) ^ j₀)⁻¹)) := by
      simpa only [hterm_inv] using hb_tend.mul_const (((π : K) ^ j₀)⁻¹)
    have hrep_b0_abs : padicAbs p K ((rep (b 0) : 𝒪[K]) : K) = 1 := by
      have hle1 : padicAbs p K ((rep (b 0) : 𝒪[K]) : K) ≤ 1 :=
        (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (rep (b 0)).2
      have hnot_lt : ¬ padicAbs p K ((rep (b 0) : 𝒪[K]) : K) < 1 := by
        rw [← mem_maximalIdeal_iff_padicAbs_lt_one (p := p), ← residue_eq_zero_iff, hrep]
        exact hb0_ne
      exact le_antisymm hle1 (le_of_not_gt hnot_lt)
    have hsum_abs_one : ∀ N : ℕ, 1 ≤ N →
        padicAbs p K (∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ n) = 1 := by
      intro N hN
      have hsplit : N = 1 + (N - 1) := (Nat.add_sub_cancel' hN).symm
      rw [hsplit, Finset.sum_range_add, Finset.sum_range_one, pow_zero, mul_one]
      have htail_lt : padicAbs p K
          (∑ k ∈ Finset.range (N - 1), ((rep (b (1 + k)) : 𝒪[K]) : K) * (π : K) ^ (1 + k)) <
          padicAbs p K ((rep (b 0) : 𝒪[K]) : K) := by
        rw [hrep_b0_abs]
        refine (padicAbs_sum_le (p := p) _ _ hπ_pos.le fun k _ ↦ ?_).trans_lt hπ_lt
        rw [padicAbs_mul, padicAbs_pow]
        have hcoef : padicAbs p K ((rep (b (1 + k)) : 𝒪[K]) : K) ≤ 1 :=
          (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (rep (b (1 + k))).2
        calc padicAbs p K ((rep (b (1 + k)) : 𝒪[K]) : K) * padicAbs p K (π : K) ^ (1 + k)
            ≤ 1 * padicAbs p K (π : K) ^ (1 + k) :=
              mul_le_mul_of_nonneg_right hcoef (pow_nonneg hπ_pos.le _)
          _ = padicAbs p K (π : K) ^ (1 + k) := one_mul _
          _ ≤ padicAbs p K (π : K) ^ 1 :=
              pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (Nat.le_add_right _ _)
          _ = padicAbs p K (π : K) := pow_one _
      rw [padicAbs_add_eq_left_of_lt (p := p) htail_lt, hrep_b0_abs]
    let _instNF : NormedField K := spectralNormedField p K
    have hb_int_nf := (tendsto_spectralNormedField_iff (p := p)).mpr hb_int
    have hnorm_tend : Filter.Tendsto
        (fun N : ℕ ↦ padicAbs p K (∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ n))
        Filter.atTop (nhds (padicAbs p K (x * ((π : K) ^ j₀)⁻¹))) :=
      hb_int_nf.norm
    have hnorm_const : Filter.Tendsto
        (fun N : ℕ ↦ padicAbs p K (∑ n ∈ Finset.range N, ((rep (b n) : 𝒪[K]) : K) * (π : K) ^ n))
        Filter.atTop (nhds (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (hsum_abs_one N hN).symm
    have hlim_one : padicAbs p K (x * ((π : K) ^ j₀)⁻¹) = 1 :=
      tendsto_nhds_unique hnorm_tend hnorm_const
    rw [padicAbs_mul, padicAbs_inv, padicAbs_zpow] at hlim_one
    exact (mul_inv_eq_one₀ (zpow_pos hπ_pos j₀).ne').mp hlim_one
  refine ⟨?_, hlead_abs⟩
  obtain ⟨i₀, hi₀_eq⟩ := exists_padicAbs_eq_uniformizer_zpow (p := p) hπ hx
  have hy_abs : padicAbs p K (x * ((π : K) ^ i₀)⁻¹) = 1 := by
    rw [padicAbs_mul, padicAbs_inv, padicAbs_zpow, hi₀_eq,
      mul_inv_cancel₀ (zpow_pos hπ_pos i₀).ne']
  have hy_mem : x * ((π : K) ^ i₀)⁻¹ ∈ 𝒪[K] :=
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mpr hy_abs.le
  let y₀ : 𝒪[K] := ⟨x * ((π : K) ^ i₀)⁻¹, hy_mem⟩
  obtain ⟨a₀, ⟨ha₀_tend, ha₀_rem⟩, _⟩ :=
    existsUnique_piAdic_expansion_integerRing (p := p) hπ rep hrep y₀
  have ha₀_zero_ne : a₀ 0 ≠ 0 := by
    intro ha0
    have hrem1 := ha₀_rem 1
    simp only [Finset.sum_range_one, pow_zero, mul_one] at hrem1
    have hrem1' : padicAbs p K (((y₀ - rep (a₀ 0) : 𝒪[K]) : K)) ≤ padicAbs p K (π : K) := by
      simpa only [AddSubgroupClass.coe_sub, pow_one] using hrem1
    have hlt1 : padicAbs p K (((y₀ - rep (a₀ 0) : 𝒪[K]) : K)) < 1 := hrem1'.trans_lt hπ_lt
    have hres_eq : residue 𝒪[K] y₀ = a₀ 0 := by
      have hm := (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) (y₀ - rep (a₀ 0))).mpr hlt1
      rw [← residue_eq_zero_iff, map_sub, hrep, sub_eq_zero] at hm
      exact hm
    have hy_in_m : y₀ ∈ 𝓂[K] := (residue_eq_zero_iff _).mp (hres_eq.trans ha0)
    have hy_lt1 : padicAbs p K (y₀ : K) < 1 :=
      (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) y₀).mp hy_in_m
    exact hy_lt1.ne hy_abs
  obtain ⟨a₁, ha₁_tend, ha₁_uniq⟩ :=
    (exists_piAdic_expansion (p := p) hπ rep hrep x).2 i₀ hi₀_eq.le
  have ha₁_eq_a₀ : a₁ = a₀ := by
    have hmul := ha₁_tend.mul_const (((π : K) ^ i₀)⁻¹)
    have ha₁_int : Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((rep (a₁ n) : 𝒪[K]) : K) * (π : K) ^ n)
        Filter.atTop (nhds (y₀ : K)) := by
      simpa only [hterm_inv] using hmul
    exact piAdic_tendsto_unique p hπ rep hrep ha₀_tend ha₁_int
  rw [ha₁_eq_a₀] at ha₁_tend ha₁_uniq
  refine ⟨(i₀, a₀), ⟨ha₀_zero_ne, ha₁_tend⟩, ?_⟩
  rintro ⟨j₀, b⟩ ⟨hb0_ne, hb_tend⟩
  have hj₀_abs := hlead_abs j₀ b hb0_ne hb_tend
  have hj₀ : j₀ = i₀ :=
    ((zpow_right_strictAnti₀ hπ_pos hπ_lt).injective (hi₀_eq.symm.trans hj₀_abs)).symm
  subst hj₀
  exact Prod.ext rfl (ha₁_uniq b hb_tend)

end PiAdicExpansion

section RootsOfUnityInIntegerRing

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- Any $(p^f - 1)$-th root of unity in $K$ has $p$-adic absolute value $1$. -/
theorem padicAbs_eq_one_of_pow_prime_pow_sub_one {ξ : K}
    (hξ : ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1) :
    padicAbs p K ξ = 1 := by
  have h2f : 2 ≤ p ^ TauCeti.inertiaDegree ℚ_[p] K := two_le_prime_pow_inertiaDegree p K
  have hsub_ne : p ^ TauCeti.inertiaDegree ℚ_[p] K - 1 ≠ 0 := by omega
  have hpow : padicAbs p K ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1 := by
    rw [← padicAbs_pow, hξ, padicAbs_one]
  exact (pow_left_inj₀ (padicAbs_nonneg _) zero_le_one hsub_ne).mp
    (by simpa using hpow)

/-- Every $(p^f - 1)$-th root of unity in $K$ belongs to the ring of integers $\mathcal{O}_K$. -/
theorem mem_integerRing_of_pow_prime_pow_sub_one {ξ : K}
    (hξ : ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1) :
    ξ ∈ 𝒪[K] :=
  (mem_integerRing_iff_padicAbs_le_one (p := p) ξ).mpr
    (padicAbs_eq_one_of_pow_prime_pow_sub_one (p := p) hξ).le

/-- The ring of integers $\mathcal{O}_K$ contains a primitive $(p^f - 1)$-th root of unity, and
its $(p^f - 1)$-th roots of unity form a set of cardinality $p^f - 1$ indexed by $\kappa_K^\times$
via the Teichmüller lift. -/
theorem lemma_2_1_roots_of_unity :
    (∃ ζ : 𝒪[K], IsPrimitiveRoot ζ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1)) ∧
      Nat.card {ξ : 𝒪[K] // ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1} =
        p ^ TauCeti.inertiaDegree ℚ_[p] K - 1 := by
  classical
  set f := TauCeti.inertiaDegree ℚ_[p] K
  have hcard : Nat.card 𝓀[K] = p ^ f := natCard_residueField_eq p K
  have h2f : 2 ≤ p ^ f := two_le_prime_pow_inertiaDegree p K
  have hsub_ne : p ^ f - 1 ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · obtain ⟨ζK, hζK⟩ := TauCeti.exists_isPrimitiveRoot_natCard_residueField_sub_one (K := K)
    rw [hcard] at hζK
    have hζ_mem : ζK ∈ 𝒪[K] := mem_integerRing_of_pow_prime_pow_sub_one (p := p) hζK.pow_eq_one
    refine ⟨⟨ζK, hζ_mem⟩, ?_⟩
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Subtype.ext (by push_cast; exact hζK.pow_eq_one), fun l hl ↦ ?_⟩
    exact hζK.dvd_of_pow_eq_one l (by simpa [Subtype.ext_iff] using hl)
  · let toF : {ξ : 𝒪[K] // ξ ^ (p ^ f - 1) = 1} → 𝓀[K]ˣ := fun ξ ↦
      Units.mk0 (residue 𝒪[K] ξ.1) fun h0 ↦ by
        have h1 : (residue 𝒪[K] ξ.1) ^ (p ^ f - 1) = 1 := by
          rw [← map_pow, ξ.2, map_one]
        rw [h0, zero_pow hsub_ne] at h1
        exact zero_ne_one h1
    let invF : 𝓀[K]ˣ → {ξ : 𝒪[K] // ξ ^ (p ^ f - 1) = 1} := fun a ↦
      ⟨TauCeti.teichmullerLift K (a : 𝓀[K]), by
        have hpow := TauCeti.teichmullerLift_pow_natCard K (a : 𝓀[K])
        rw [hcard] at hpow
        have hne0 : TauCeti.teichmullerLift K (a : 𝓀[K]) ≠ 0 := by
          intro h0
          have hres := congrArg (residue 𝒪[K]) h0
          rw [TauCeti.residue_teichmullerLift, map_zero] at hres
          exact a.ne_zero hres
        have hpow' : TauCeti.teichmullerLift K (a : 𝓀[K]) ^ (p ^ f - 1) *
            TauCeti.teichmullerLift K (a : 𝓀[K]) = 1 * TauCeti.teichmullerLift K (a : 𝓀[K]) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow, one_mul]
        exact mul_right_cancel₀ hne0 hpow'⟩
    let hbij : {ξ : 𝒪[K] // ξ ^ (p ^ f - 1) = 1} ≃ 𝓀[K]ˣ :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨ξ, hξ⟩ ↦ by
          apply Subtype.ext
          dsimp only [toF, invF]
          symm
          apply (TauCeti.eq_teichmullerLift_iff K).mpr
          refine ⟨rfl, ?_⟩
          rw [hcard, ← Nat.sub_add_cancel (by omega : 1 ≤ p ^ f), pow_succ, hξ, one_mul]
        right_inv := fun a ↦ by
          ext1
          dsimp only [toF, invF]
          exact TauCeti.residue_teichmullerLift K (a : 𝓀[K]) }
    rw [Nat.card_congr hbij, Nat.card_units, hcard]

/-- For every unit $x \in \mathcal{O}_K \setminus \mathfrak{m}_K$, the open unit ball
$D(x, 1) = \{y \in K \mid |x - y|_p < 1\}$ contains a unique $(p^f - 1)$-th root of unity in
$\mathcal{O}_K$ (namely the Teichmüller lift of $\bar{x}$). -/
theorem lemma_2_1_unique_root_in_ball {x : 𝒪[K]} (hx : x ∉ 𝓂[K]) :
    ∃! ξ : 𝒪[K], ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1 ∧
      padicAbs p K ((x : K) - (ξ : K)) < 1 := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  have hcard : Nat.card 𝓀[K] = p ^ f := natCard_residueField_eq p K
  have h2f : 2 ≤ p ^ f := two_le_prime_pow_inertiaDegree p K
  have hge1 : 1 ≤ p ^ f := by omega
  let ξ0 : 𝒪[K] := TauCeti.teichmullerLift K (residue 𝒪[K] x)
  have hres_ne : residue 𝒪[K] x ≠ 0 := by rwa [ne_eq, residue_eq_zero_iff]
  have hξ0_ne : ξ0 ≠ 0 := by
    intro h0
    have hres := congrArg (residue 𝒪[K]) h0
    rw [TauCeti.residue_teichmullerLift, map_zero] at hres
    exact hres_ne hres
  refine ⟨ξ0, ⟨?_, ?_⟩, ?_⟩
  · have hpow := TauCeti.teichmullerLift_pow_natCard K (residue 𝒪[K] x)
    rw [hcard] at hpow
    exact mul_right_cancel₀ hξ0_ne (by rw [← pow_succ, Nat.sub_add_cancel hge1, hpow, one_mul])
  · rw [show (x : K) - (ξ0 : K) = ((x - ξ0 : 𝒪[K]) : K) from rfl,
      ← mem_maximalIdeal_iff_padicAbs_lt_one (p := p),
      ← residue_eq_zero_iff, map_sub, TauCeti.residue_teichmullerLift, sub_self]
  · rintro η ⟨hη_pow, hη_dist⟩
    rw [show (x : K) - (η : K) = ((x - η : 𝒪[K]) : K) from rfl,
      ← mem_maximalIdeal_iff_padicAbs_lt_one (p := p),
      ← residue_eq_zero_iff, map_sub, sub_eq_zero] at hη_dist
    apply (TauCeti.eq_teichmullerLift_iff K).mpr
    refine ⟨hη_dist.symm, ?_⟩
    rw [hcard, ← Nat.sub_add_cancel hge1, pow_succ, hη_pow, one_mul]

/-- The ring of integers $\mathcal{O}_K$ contains all $(p^f - 1)$-th roots of unity of $K$ (which
number $p^f - 1$ and include a primitive $(p^f - 1)$-th root of unity), and for every
$x \in \mathcal{O}_K \setminus \mathfrak{m}_K$ the open ball $D(x, 1)$ contains a unique
$(p^f - 1)$-th root of unity in $K$. -/
theorem lemma_2_1 :
    ((∀ ξ : K, ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1 → ξ ∈ 𝒪[K]) ∧
      (∃ ζ : 𝒪[K], IsPrimitiveRoot ζ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1)) ∧
      Nat.card {ξ : 𝒪[K] // ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1} =
        p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) ∧
    (∀ x : 𝒪[K], x ∉ 𝓂[K] →
      ∃! ξ : K, ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1 ∧
        padicAbs p K ((x : K) - ξ) < 1) := by
  refine ⟨⟨fun _ ↦ mem_integerRing_of_pow_prime_pow_sub_one (p := p), lemma_2_1_roots_of_unity⟩,
    fun x hx ↦ ?_⟩
  obtain ⟨ξ0, ⟨hξ0_pow, hξ0_dist⟩, huniq⟩ := lemma_2_1_unique_root_in_ball (p := p) hx
  refine ⟨(ξ0 : K), ⟨by exact_mod_cast hξ0_pow, hξ0_dist⟩, fun η ⟨hη_pow, hη_dist⟩ ↦ ?_⟩
  have hη_mem : η ∈ 𝒪[K] := mem_integerRing_of_pow_prime_pow_sub_one (p := p) hη_pow
  have hη_pow' : (⟨η, hη_mem⟩ : 𝒪[K]) ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1 :=
    Subtype.ext (by push_cast; exact hη_pow)
  exact congrArg Subtype.val (huniq ⟨η, hη_mem⟩ ⟨hη_pow', hη_dist⟩)

end RootsOfUnityInIntegerRing

end Papers.arxiv_2401_06314
