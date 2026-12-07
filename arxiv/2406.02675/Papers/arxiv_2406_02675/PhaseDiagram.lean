module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Watanabe, "On perturbation around
   closed exclusion processes", arXiv:2406.02675 (v3), https://arxiv.org/abs/2406.02675v3, DOI:
   https://doi.org/10.21468/SciPostPhys.17.3.092. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2406_02675.ClosedASEP

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Perturbative Phase Diagrams and Thermodynamic Limits of Open ASEP and Open ASEP-LK

Formalization of the $q = 0$ totally asymmetric simple exclusion process (TASEP) step-function
stationary sectors, the leading-order single-site particle number density of the open ASEP and its
thermodynamic phase diagram (low-density, coexistence, and high-density phases), the Pochhammer
sector-weight representation of the open ASEP with Langmuir kinetics (open ASEP-LK) at $q = 0$
together with the boundary-factor corrections at $i = 1$ and $N = L$, and the large-$L$
hydrodynamic scaling ratio and domain-wall phase boundaries for general $0 \le q < 1$ from
Masataka Watanabe, *On perturbation around closed exclusion processes* (`arXiv:2406.02675v3`).

## Main declarations

- `Papers.arxiv_2406_02675.qBinom_zero_left`,
  `Papers.arxiv_2406_02675.rightStepConfig`,
  `Papers.arxiv_2406_02675.asepExponent_eq_zero_iff`,
  `Papers.arxiv_2406_02675.closedASEPStationary_zero_eq_basisKet`,
  `Papers.arxiv_2406_02675.siteOccupation_closedASEPStationary_zero`: $q = 0$ evaluation of the
  Gaussian $q$-binomial coefficient, the right-packed $N$-particle configuration, characterization
  of vanishing Bethe-ansatz exponent, collapse of $\lvert S_N \rangle$ at $q = 0$ to the single
  right-packed basis ket, and the step-function particle density $\langle \tau_i \rangle_N$.
- `Papers.arxiv_2406_02675.sectorAdsorptionRate_openASEP_zero_of_lt`,
  `Papers.arxiv_2406_02675.sectorAdsorptionRate_openASEP_zero_self`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate_openASEP_zero`,
  `Papers.arxiv_2406_02675.sectorWeight_openASEP_zero`,
  `Papers.arxiv_2406_02675.siteOccupation_openASEP_zero_eq_div_sum`,
  `Papers.arxiv_2406_02675.siteOccupation_openASEP_zero`,
  `Papers.arxiv_2406_02675.siteOccupation_openASEP_zero_of_eq`,
  `Papers.arxiv_2406_02675.openASEPDensityZero`: $q = 0$ open ASEP sector rates, geometric
  sector weights $p_N = (\alpha / \beta)^N$, and exact finite-lattice single-site density formulas
  for $\alpha / \beta \ne 1$ and $\alpha / \beta = 1$.
- `Papers.arxiv_2406_02675.tendsto_openASEPDensityZero_lowDensity_boundary`,
  `Papers.arxiv_2406_02675.tendsto_openASEPDensityZero_lowDensity_bulk`,
  `Papers.arxiv_2406_02675.tendsto_openASEPDensityZero_coexistence`,
  `Papers.arxiv_2406_02675.tendsto_openASEPDensityZero_highDensity_boundary`,
  `Papers.arxiv_2406_02675.tendsto_openASEPDensityZero_highDensity_bulk`: thermodynamic limits
  ($L \to \infty$) of the open ASEP density profile in the low-density ($0 \le \alpha / \beta < 1$),
  coexistence ($\alpha / \beta = 1$), and high-density ($\alpha / \beta > 1$) phases.
- `Papers.arxiv_2406_02675.sectorAdsorptionRate_openASEPLK_zero_of_lt`,
  `Papers.arxiv_2406_02675.sectorAdsorptionRate_openASEPLK_zero_self`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate_openASEPLK_zero_of_lt`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate_openASEPLK_zero_self`,
  `Papers.arxiv_2406_02675.sectorWeight_openASEPLK_zero_eq_mul_prod`,
  `Papers.arxiv_2406_02675.sectorWeight_openASEPLK_zero_eq_ascPochhammer`,
  `Papers.arxiv_2406_02675.sectorWeight_openASEPLK_zero_top_eq_ascPochhammer`,
  `Papers.arxiv_2406_02675.sectorWeight_openASEPLK_zero_succ`,
  `Papers.arxiv_2406_02675.openASEPLK_sectorWeight_zero_counterexample`: $q = 0$ open ASEP-LK
  sector rates, repaired Pochhammer formula for $p_N$ via Mathlib's `ascPochhammer` with the
  $i = 1$ boundary prefactor $(\alpha + a(L - 2)) / (\alpha + a(L - 1))$ (and the additional
  $N = L$ boundary factor $(\beta + b(L - 1)) / (\beta + b(L - 2))$), bulk step ratio for
  $1 \le N \le L - 2$, and concrete $L = 3, N = 1$ counterexample to the unadjusted Pochhammer
  expression.
- `Papers.arxiv_2406_02675.openASEPLKAsymptoticRatio`,
  `Papers.arxiv_2406_02675.domainWallPos`,
  `Papers.arxiv_2406_02675.openASEPLKAdsorptionFormula`,
  `Papers.arxiv_2406_02675.openASEPLKDesorptionFormula`,
  `Papers.arxiv_2406_02675.openASEPLK_stepRatio_zero_sub_asymptoticRatio`,
  `Papers.arxiv_2406_02675.tendsto_openASEPLK_stepRatio_zero`,
  `Papers.arxiv_2406_02675.tendsto_openASEPLK_stepRatio`,
  `Papers.arxiv_2406_02675.tendsto_openASEPLK_sectorRate_stepRatio`,
  `Papers.arxiv_2406_02675.openASEPLKAsymptoticRatio_lt_one_iff`,
  `Papers.arxiv_2406_02675.openASEPLKAsymptoticRatio_eq_one_iff`,
  `Papers.arxiv_2406_02675.one_lt_openASEPLKAsymptoticRatio_iff`,
  `Papers.arxiv_2406_02675.one_lt_domainWallPos_iff`,
  `Papers.arxiv_2406_02675.domainWallPos_mem_Ioo_iff`,
  `Papers.arxiv_2406_02675.domainWallPos_lt_zero_iff`: thermodynamic scaling limit of the open
  ASEP-LK weight ratio $p_{L-i+1} / p_{L-i}$ at $q = 0$ and for general $0 \le q < 1$, domain-wall
  position $x_d = (\Omega_b - \alpha + \beta) / (\Omega_a + \Omega_b)$, and phase boundary
  characterizations.

## Source correspondence

- `scipost.tex` (`arXiv:2406.02675v3`):
  - Section 4.1, eq. (4.17)–(4.21) and Figures 1–2.
  - Section 4.2, eq. (4.22)–(4.27) and Figures 3–4.

## Formalization Notes

- In Section 4.2, eq. (4.24) (`arXiv:2406.02675v3`, p. 11), the $q = 0$ Pochhammer expression
  $p_N = (-a/b)^N \frac{(-L - \alpha/a + 1)_N}{(\beta/b)_N}$ uses the bulk formula
  $A_{i-1} = a(i - 2)$ at $i = 1$ (giving $A_L - A_0 = \alpha + a(L - 1)$ instead of the actual
  boundary value $A_L - A_0 = A_L = \alpha + a(L - 2)$ since $A_0 = 0$) and the bulk formula
  $B_L = \beta + b(L - 1)$ at $N = L$ (instead of the actual boundary value $B_L = \beta +
  b(L - 2)$). For $1 \le N \le L - 1$, the exact weight includes the constant boundary factor
  $\frac{\alpha + a(L - 2)}{\alpha + a(L - 1)}$ (`sectorWeight_openASEPLK_zero_eq_ascPochhammer`,
  with counterexample `openASEPLK_sectorWeight_zero_counterexample` at $L = 3, N = 1$); at
  $N = L$, it additionally carries the boundary factor $\frac{\beta + b(L - 1)}{\beta + b(L - 2)}$
  (`sectorWeight_openASEPLK_zero_top_eq_ascPochhammer`). For $1 \le N \le L - 2$, the $i = 1$
  factor cancels in the consecutive ratio $p_{N+1} / p_N$ (`sectorWeight_openASEPLK_zero_succ`).
-/

@[expose] public section

namespace Papers.arxiv_2406_02675

noncomputable section

/-! ### TASEP ($q = 0$) right-packed configuration and single-site particle density -/

/-- At $q = 0$, the Gaussian $q$-binomial coefficient $\binom{L}{N}_0$ equals $1$ whenever
$N \le L$. -/
@[simp, grind =]
theorem qBinom_zero_left {L N : ℕ} (hN : N ≤ L) :
    QAnalogue.qBinom (0 : ℝ) L N = 1 := by
  induction L generalizing N with
  | zero =>
    obtain rfl : N = 0 := Nat.eq_zero_of_le_zero hN
    simp
  | succ L ih =>
    cases N with
    | zero => simp
    | succ N =>
      rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero N), zero_mul, zero_add,
        ih (Nat.le_of_succ_le_succ hN)]

/-- The right-packed $N$-particle configuration $\{i \in \mathrm{Fin}\,L \mid L - N \le i\}$ on $L$
lattice sites, in which the rightmost $N$ sites are occupied. -/
def rightStepConfig (L N : ℕ) : Finset (Fin L) :=
  Finset.univ.filter (fun i : Fin L ↦ L - N ≤ i.1)

theorem rightStepConfig_def (L N : ℕ) :
    rightStepConfig L N = Finset.univ.filter (fun i : Fin L ↦ L - N ≤ i.1) := rfl

@[simp, grind =]
theorem mem_rightStepConfig {L N : ℕ} {i : Fin L} :
    i ∈ rightStepConfig L N ↔ L - N ≤ i.1 := by
  simp [rightStepConfig_def]

@[simp, grind =]
theorem rightStepConfig_zero (L : ℕ) : rightStepConfig L 0 = ∅ := by
  ext i
  simp only [mem_rightStepConfig, Nat.sub_zero, Finset.notMem_empty, iff_false]
  exact Nat.not_le_of_lt i.2

@[simp, grind =]
theorem rightStepConfig_self (L : ℕ) : rightStepConfig L L = Finset.univ := by
  ext i
  simp [mem_rightStepConfig]

/-- The right-packed configuration `rightStepConfig L N` has cardinality $N$ whenever $N \le L$. -/
@[simp, grind =]
theorem card_rightStepConfig {L N : ℕ} (hN : N ≤ L) :
    (rightStepConfig L N).card = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hLpos : 0 < L := lt_of_lt_of_le hNpos hN
    conv_rhs => rw [← Finset.card_range N]
    refine Finset.card_nbij' (fun i : Fin L ↦ L - 1 - i.1)
      (fun k : ℕ ↦ ⟨L - 1 - k, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, mem_rightStepConfig] at hi
      rw [Finset.mem_coe, Finset.mem_range]; dsimp; have := i.2; omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      rw [Finset.mem_coe, mem_rightStepConfig]; dsimp; omega
    · intro i hi
      rw [Finset.mem_coe, mem_rightStepConfig] at hi
      ext; dsimp; have := i.2; omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk; dsimp; omega

/-- For $N \le L$, the right-packed configuration `rightStepConfig L N` belongs to the $N$-particle
sector `sectorFinset L N`. -/
theorem rightStepConfig_mem_sectorFinset {L N : ℕ} (hN : N ≤ L) :
    rightStepConfig L N ∈ sectorFinset L N := by
  rw [mem_sectorFinset, card_rightStepConfig hN]

private theorem sum_sub_rightStepConfig {L N : ℕ} (hN : N ≤ L) :
    (∑ i ∈ rightStepConfig L N, (L - 1 - i.1)) = N.choose 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hLpos : 0 < L := lt_of_lt_of_le hNpos hN
    have hbij :
        (∑ i ∈ rightStepConfig L N, (L - 1 - i.1)) = ∑ k ∈ Finset.range N, k := by
      refine Finset.sum_nbij' (fun i : Fin L ↦ L - 1 - i.1)
        (fun k : ℕ ↦ ⟨L - 1 - k, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_rightStepConfig] at hi; rw [Finset.mem_range]; have := i.2; omega
      · intro k hk
        rw [Finset.mem_range] at hk; rw [mem_rightStepConfig]; dsimp; omega
      · intro i hi
        rw [mem_rightStepConfig] at hi; ext; dsimp; have := i.2; omega
      · intro k hk
        rw [Finset.mem_range] at hk; dsimp; omega
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_id, Nat.choose_two_right]

/-- For an $N$-particle configuration $s \in \mathrm{sectorFinset}\,L\,N$ ($N \le L$) distinct from
`rightStepConfig L N`, the site sum $\sum_{i \in s} (L - 1 - i)$ is strictly greater than
$\binom{N}{2}$. -/
theorem choose_two_lt_sum_sub_of_ne_rightStepConfig {L N : ℕ} (hN : N ≤ L)
    {s : Finset (Fin L)} (hs : s ∈ sectorFinset L N) (hne : s ≠ rightStepConfig L N) :
    N.choose 2 < ∑ i ∈ s, (L - 1 - i.1) := by
  rw [mem_sectorFinset] at hs
  set r := rightStepConfig L N
  have hr_card : r.card = N := card_rightStepConfig hN
  have hsum_r : (∑ i ∈ r, (L - 1 - i.1)) = N.choose 2 := sum_sub_rightStepConfig hN
  have h1 := Finset.card_inter_add_card_sdiff s r
  have h2 := Finset.card_inter_add_card_sdiff r s
  rw [Finset.inter_comm] at h2
  have hcard_sdiff : (r \ s).card = (s \ r).card := by omega
  have hsdiff_pos : 0 < (s \ r).card := by
    rw [Finset.card_pos, Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hN_pos : 1 ≤ N := by omega
  have hle_r : (∑ j ∈ r \ s, (L - 1 - j.1)) ≤ (r \ s).card * (N - 1) := by
    calc
      (∑ j ∈ r \ s, (L - 1 - j.1)) ≤ ∑ _j ∈ r \ s, (N - 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_sdiff, mem_rightStepConfig] at hj; have := j.2; omega
      _ = (r \ s).card * (N - 1) := by simp
  have hle_s : (s \ r).card * N ≤ ∑ i ∈ s \ r, (L - 1 - i.1) := by
    calc
      (s \ r).card * N = ∑ _i ∈ s \ r, N := by simp
      _ ≤ ∑ i ∈ s \ r, (L - 1 - i.1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_sdiff, mem_rightStepConfig] at hi; have := i.2; omega
  have hlt_mid : (r \ s).card * (N - 1) < (s \ r).card * N := by
    rw [hcard_sdiff]; exact (Nat.mul_lt_mul_left hsdiff_pos).mpr (by omega)
  have hsplit_r :
      (∑ i ∈ r \ s, (L - 1 - i.1)) + (∑ i ∈ s ∩ r, (L - 1 - i.1)) =
        ∑ i ∈ r, (L - 1 - i.1) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter r s),
      Finset.sdiff_union_inter]
  have hsplit_s :
      (∑ i ∈ s \ r, (L - 1 - i.1)) + (∑ i ∈ s ∩ r, (L - 1 - i.1)) =
        ∑ i ∈ s, (L - 1 - i.1) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s r), Finset.sdiff_union_inter]
  omega

/-- For every $N$-particle configuration $s \in \mathrm{sectorFinset}\,L\,N$ ($N \le L$), the site
sum $\sum_{i \in s} (L - 1 - i)$ is at least $\binom{N}{2}$. -/
theorem choose_two_le_sum_sub_of_mem_sectorFinset {L N : ℕ} (hN : N ≤ L)
    {s : Finset (Fin L)} (hs : s ∈ sectorFinset L N) :
    N.choose 2 ≤ ∑ i ∈ s, (L - 1 - i.1) := by
  by_cases hsr : s = rightStepConfig L N
  · subst hsr
    exact (sum_sub_rightStepConfig hN).ge
  · exact (choose_two_lt_sum_sub_of_ne_rightStepConfig hN hs hsr).le

/-- The Bethe-ansatz exponent of `rightStepConfig L N` ($N \le L$) vanishes. -/
@[simp, grind =]
theorem asepExponent_rightStepConfig {L N : ℕ} (hN : N ≤ L) :
    asepExponent L (rightStepConfig L N) = 0 := by
  rw [asepExponent_def, card_rightStepConfig hN, sum_sub_rightStepConfig hN, Nat.sub_self]

/-- Among all $N$-particle configurations $s \in \mathrm{sectorFinset}\,L\,N$ ($N \le L$), the
Bethe-ansatz exponent `asepExponent L s` vanishes if and only if $s$ is the right-packed
configuration `rightStepConfig L N`. -/
theorem asepExponent_eq_zero_iff {L N : ℕ} (hN : N ≤ L)
    {s : Finset (Fin L)} (hs : s ∈ sectorFinset L N) :
    asepExponent L s = 0 ↔ s = rightStepConfig L N := by
  constructor
  · intro hexp
    by_contra hne
    have hlt := choose_two_lt_sum_sub_of_ne_rightStepConfig hN hs hne
    rw [asepExponent_def, mem_sectorFinset.mp hs] at hexp
    omega
  · rintro rfl
    exact asepExponent_rightStepConfig hN

/-- At $q = 0$, the unnormalized Bethe-ansatz weight of $s \in \mathrm{sectorFinset}\,L\,N$
($N \le L$) equals $1$ for `rightStepConfig L N` and $0$ for all other configurations. -/
theorem asepUnnormWeight_zero {L N : ℕ} (hN : N ≤ L)
    {s : Finset (Fin L)} (hs : s ∈ sectorFinset L N) :
    asepUnnormWeight L 0 s = if s = rightStepConfig L N then 1 else 0 := by
  rw [asepUnnormWeight_def]
  by_cases hsr : s = rightStepConfig L N
  · subst hsr
    simp [asepExponent_rightStepConfig hN]
  · have hexp : asepExponent L s ≠ 0 := fun h ↦ hsr ((asepExponent_eq_zero_iff hN hs).mp h)
    simp [hsr, hexp]

/-- At $q = 0$, the $N$-particle stationary state $\lvert S_N \rangle$ ($N \le L$) of the closed
ASEP collapses to the single basis ket $\lvert \mathrm{rightStepConfig}\,L\,N \rangle$. -/
theorem closedASEPStationary_zero_eq_basisKet {L N : ℕ} (hN : N ≤ L) :
    closedASEPStationary L 0 N = basisKet (rightStepConfig L N) := by
  ext s
  rw [closedASEPStationary_apply, qBinom_zero_left hN, inv_one, one_mul]
  by_cases hs : s.card = N
  · have hmem : s ∈ sectorFinset L N := mem_sectorFinset.mpr hs
    simp only [hs, ↓reduceIte, asepUnnormWeight_zero hN hmem]
    by_cases hsr : s = rightStepConfig L N
    · subst hsr
      simp
    · simp [hsr, basisKet_of_ne hsr]
  · have hsr : s ≠ rightStepConfig L N := fun h ↦ hs (h ▸ card_rightStepConfig hN)
    simp [hs, basisKet_of_ne hsr]

/-- Single-site particle occupation of a single basis ket $\lvert t \rangle$. -/
@[simp, grind =]
theorem siteOccupation_basisKet {L : ℕ} (i : Fin L) (t : Finset (Fin L)) :
    siteOccupation i (basisKet t) = if i ∈ t then 1 else 0 := by
  rw [siteOccupation_def]
  by_cases hi : i ∈ t
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single t]
    · exact basisKet_self t
    · intro s _ hst
      exact basisKet_of_ne hst
    · intro ht
      rw [Finset.mem_filter] at ht
      exact False.elim (ht ⟨Finset.mem_univ t, hi⟩)
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_filter] at hs
    have hst : s ≠ t := fun h ↦ hi (h ▸ hs.2)
    exact basisKet_of_ne hst

/-- Step-function formula for the single-site particle number density $\langle \tau_i \rangle_N$ of
the $N$-particle closed ASEP stationary state $\lvert S_N \rangle$ at $q = 0$ ($N \le L$). -/
theorem siteOccupation_closedASEPStationary_zero {L N : ℕ} (hN : N ≤ L) (i : Fin L) :
    siteOccupation i (closedASEPStationary L 0 N) = if L - N ≤ i.1 then 1 else 0 := by
  simp [closedASEPStationary_zero_eq_basisKet hN]

/-- Linearity of `siteOccupation`: addition. -/
@[simp, grind =]
theorem siteOccupation_add {L : ℕ} (i : Fin L) (ψ₁ ψ₂ : StateSpace L) :
    siteOccupation i (ψ₁ + ψ₂) = siteOccupation i ψ₁ + siteOccupation i ψ₂ := by
  simp only [siteOccupation_def, Pi.add_apply, Finset.sum_add_distrib]

/-- Linearity of `siteOccupation`: scalar multiplication. -/
@[simp, grind =]
theorem siteOccupation_smul {L : ℕ} (i : Fin L) (c : ℝ) (ψ : StateSpace L) :
    siteOccupation i (c • ψ) = c * siteOccupation i ψ := by
  simp only [siteOccupation_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Linearity of `siteOccupation`: finite sums. -/
theorem siteOccupation_sum {L : ℕ} {ι : Type*} (i : Fin L) (s : Finset ι)
    (f : ι → StateSpace L) :
    siteOccupation i (∑ x ∈ s, f x) = ∑ x ∈ s, siteOccupation i (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [siteOccupation_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, siteOccupation_add, ih, Finset.sum_insert ha]

/-- Single-site particle occupation of `leadingStationaryState L S α β` expressed as a weighted
sector average. -/
theorem siteOccupation_leadingStationaryState (L : ℕ) (S : ℕ → StateSpace L)
    (α β : Fin L → ℝ) (i : Fin L) :
    siteOccupation i (leadingStationaryState L S α β) =
      (∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N * siteOccupation i (S N)) /
        (∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N) := by
  rw [leadingStationaryState_def, siteOccupation_smul, siteOccupation_sum, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [siteOccupation_smul]

/-- At $q = 0$, the single-site particle number density of the leading-order stationary state for
any adsorption/desorption profile $(\alpha, \beta)$ is the ratio of partial sector-weight sums
$\sum_{N = L - i}^L p_N / \sum_{N = 0}^L p_N$. -/
theorem siteOccupation_leadingStationaryState_closedASEP_zero (L : ℕ)
    (α β : Fin L → ℝ) (i : Fin L) :
    siteOccupation i (leadingStationaryState L (closedASEPStationary L 0) α β) =
      (∑ N ∈ Finset.Icc (L - i.1) L,
        sectorWeight L (closedASEPStationary L 0) α β N) /
      (∑ N ∈ Finset.range (L + 1),
        sectorWeight L (closedASEPStationary L 0) α β N) := by
  rw [siteOccupation_leadingStationaryState]
  congr 1
  have hrew :
      (∑ N ∈ Finset.range (L + 1),
        sectorWeight L (closedASEPStationary L 0) α β N *
          siteOccupation i (closedASEPStationary L 0 N)) =
      ∑ N ∈ Finset.range (L + 1),
        if L - N ≤ i.1 then sectorWeight L (closedASEPStationary L 0) α β N else 0 := by
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [Finset.mem_range] at hN
    rw [siteOccupation_closedASEPStationary_zero (Nat.le_of_lt_succ hN) i, mul_ite, mul_one,
      mul_zero]
  rw [hrew, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext N
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  have hi := i.2
  omega

/-- At $q = 0$, the $N$-particle sector adsorption rate ($N \le L$) is the sum of $\alpha_i$ over
the right-packed configuration `rightStepConfig L N`. -/
theorem sectorAdsorptionRate_closedASEPStationary_zero {L N : ℕ} (hN : N ≤ L)
    (α : Fin L → ℝ) :
    sectorAdsorptionRate L (closedASEPStationary L 0) α N =
      ∑ i ∈ rightStepConfig L N, α i := by
  rw [sectorAdsorptionRate_def, closedASEPStationary_zero_eq_basisKet hN,
    Finset.sum_eq_single (rightStepConfig L N)]
  · rw [basisKet_self, one_mul]
  · intro s _ hsr
    rw [basisKet_of_ne hsr, zero_mul]
  · intro hnotMem
    exact False.elim (hnotMem (rightStepConfig_mem_sectorFinset hN))

/-- At $q = 0$, the $N$-particle sector desorption rate ($N \le L$) is the sum of $\beta_i$ over
the right-packed configuration `rightStepConfig L N`. -/
theorem sectorDesorptionRate_closedASEPStationary_zero {L N : ℕ} (hN : N ≤ L)
    (β : Fin L → ℝ) :
    sectorDesorptionRate L (closedASEPStationary L 0) β N =
      ∑ i ∈ rightStepConfig L N, β i :=
  sectorAdsorptionRate_closedASEPStationary_zero hN β

/-! ### Open ASEP and open ASEP-LK sector rates at $q = 0$ -/

private theorem sum_rightStepConfig_openASEPLKAlpha {L N : ℕ} (hL : 2 ≤ L) (hN : N ≤ L)
    (α a δ : ℝ) :
    (∑ i ∈ rightStepConfig L N, openASEPLKAlpha L α a δ i) =
      (N : ℝ) * a + (if N = L then α - a else 0) + (if 1 ≤ N then δ - a else 0) := by
  let i₀ : Fin L := ⟨0, by omega⟩
  let i₁ : Fin L := ⟨L - 1, by omega⟩
  have hpoint :
      ∀ i ∈ rightStepConfig L N,
        openASEPLKAlpha L α a δ i =
          a + (if i = i₀ then α - a else 0) + (if i = i₁ then δ - a else 0) := by
    intro i _
    have hi0 : (i.1 = 0) ↔ i = i₀ := by
      constructor
      · intro h
        ext
        exact h
      · intro h
        exact congrArg Fin.val h
    have hi1 : (i.1 + 1 = L) ↔ i = i₁ := by
      constructor
      · intro h
        ext
        dsimp [i₁]
        omega
      · intro h
        have hval := congrArg Fin.val h
        dsimp [i₁] at hval
        omega
    rw [openASEPLKAlpha_apply]
    have hne01 : i₀ ≠ i₁ := by
      intro h
      have hval := congrArg Fin.val h
      dsimp [i₀, i₁] at hval
      omega
    by_cases h0 : i = i₀
    · subst h0
      have h0' : i₀.1 = 0 := rfl
      simp [h0', hne01]
    · have h0' : i.1 ≠ 0 := fun h ↦ h0 (hi0.mp h)
      by_cases h1 : i = i₁
      · subst h1
        have h1' : i₁.1 + 1 = L := by
          dsimp [i₁]
          omega
        simp [h0', h1', Ne.symm hne01]
      · have h1' : i.1 + 1 ≠ L := fun h ↦ h1 (hi1.mp h)
        simp [h0, h0', h1, h1']
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, card_rightStepConfig hN, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  have hmem0 : i₀ ∈ rightStepConfig L N ↔ N = L := by
    rw [mem_rightStepConfig]
    dsimp [i₀]
    omega
  have hmem1 : i₁ ∈ rightStepConfig L N ↔ 1 ≤ N := by
    rw [mem_rightStepConfig]
    dsimp [i₁]
    omega
  simp only [hmem0, hmem1]

private theorem sum_rightStepConfig_openASEPLKBeta {L N : ℕ} (hL : 2 ≤ L) (hN : N ≤ L)
    (γ b β : ℝ) :
    (∑ i ∈ rightStepConfig L N, openASEPLKBeta L γ b β i) =
      (N : ℝ) * b + (if N = L then γ - b else 0) + (if 1 ≤ N then β - b else 0) :=
  sum_rightStepConfig_openASEPLKAlpha hL hN γ b β

/-- At $q = 0$, the sector adsorption rate $A_N$ of the open ASEP-LK ($\delta = 0$, $2 \le L$)
equals $a(N - 1)$ for $1 \le N \le L - 1$. -/
theorem sectorAdsorptionRate_openASEPLK_zero_of_lt {L N : ℕ} (hL : 2 ≤ L)
    (h1 : 1 ≤ N) (hN : N ≤ L - 1) (α a : ℝ) :
    sectorAdsorptionRate L (closedASEPStationary L 0) (openASEPLKAlpha L α a 0) N =
      a * ((N : ℝ) - 1) := by
  have hNL : N ≤ L := by omega
  have hne : N ≠ L := by omega
  rw [sectorAdsorptionRate_closedASEPStationary_zero hNL,
    sum_rightStepConfig_openASEPLKAlpha hL hNL]
  simp only [hne, ↓reduceIte, h1]
  ring

/-- At $q = 0$, the top-sector adsorption rate $A_L$ of the open ASEP-LK ($\delta = 0$, $2 \le L$)
equals $\alpha + a(L - 2)$. -/
theorem sectorAdsorptionRate_openASEPLK_zero_self {L : ℕ} (hL : 2 ≤ L) (α a : ℝ) :
    sectorAdsorptionRate L (closedASEPStationary L 0) (openASEPLKAlpha L α a 0) L =
      α + a * ((L : ℝ) - 2) := by
  have h1 : 1 ≤ L := by omega
  rw [sectorAdsorptionRate_closedASEPStationary_zero le_rfl,
    sum_rightStepConfig_openASEPLKAlpha hL le_rfl]
  simp only [↓reduceIte, h1]
  ring

/-- At $q = 0$, the sector desorption rate $B_N$ of the open ASEP-LK ($\gamma = 0$, $2 \le L$)
equals $b(N - 1) + \beta$ for $1 \le N \le L - 1$. -/
theorem sectorDesorptionRate_openASEPLK_zero_of_lt {L N : ℕ} (hL : 2 ≤ L)
    (h1 : 1 ≤ N) (hN : N ≤ L - 1) (b β : ℝ) :
    sectorDesorptionRate L (closedASEPStationary L 0) (openASEPLKBeta L 0 b β) N =
      b * ((N : ℝ) - 1) + β := by
  have hNL : N ≤ L := by omega
  have hne : N ≠ L := by omega
  rw [sectorDesorptionRate_closedASEPStationary_zero hNL,
    sum_rightStepConfig_openASEPLKBeta hL hNL]
  simp only [hne, ↓reduceIte, h1]
  ring

/-- At $q = 0$, the top-sector desorption rate $B_L$ of the open ASEP-LK ($\gamma = 0$, $2 \le L$)
equals $b(L - 2) + \beta$. -/
theorem sectorDesorptionRate_openASEPLK_zero_self {L : ℕ} (hL : 2 ≤ L) (b β : ℝ) :
    sectorDesorptionRate L (closedASEPStationary L 0) (openASEPLKBeta L 0 b β) L =
      b * ((L : ℝ) - 2) + β := by
  have h1 : 1 ≤ L := by omega
  rw [sectorDesorptionRate_closedASEPStationary_zero le_rfl,
    sum_rightStepConfig_openASEPLKBeta hL le_rfl]
  simp only [↓reduceIte, h1]
  ring

/-! ### Open ASEP at $q = 0$ and its thermodynamic phase diagram -/

/-- At $q = 0$, the sector adsorption rate $A_N$ of the open ASEP without Langmuir kinetics
($a = \delta = 0$, $2 \le L$) vanishes for all $N < L$. -/
theorem sectorAdsorptionRate_openASEP_zero_of_lt {L N : ℕ} (hL : 2 ≤ L) (hN : N < L) (α : ℝ) :
    sectorAdsorptionRate L (closedASEPStationary L 0) (openASEPLKAlpha L α 0 0) N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact sectorAdsorptionRate_zero L (closedASEPStationary L 0) (openASEPLKAlpha L α 0 0)
  · rw [sectorAdsorptionRate_openASEPLK_zero_of_lt hL hpos (by omega), zero_mul]

/-- At $q = 0$, the top-sector adsorption rate $A_L$ of the open ASEP without Langmuir kinetics
($a = \delta = 0$, $2 \le L$) equals $\alpha$. -/
theorem sectorAdsorptionRate_openASEP_zero_self {L : ℕ} (hL : 2 ≤ L) (α : ℝ) :
    sectorAdsorptionRate L (closedASEPStationary L 0) (openASEPLKAlpha L α 0 0) L = α := by
  rw [sectorAdsorptionRate_openASEPLK_zero_self hL, zero_mul, add_zero]

/-- At $q = 0$, the sector desorption rate $B_N$ of the open ASEP without Langmuir kinetics
($\gamma = b = 0$, $2 \le L$) equals $\beta$ for all $1 \le N \le L$. -/
theorem sectorDesorptionRate_openASEP_zero {L N : ℕ} (hL : 2 ≤ L)
    (h1 : 1 ≤ N) (hN : N ≤ L) (β : ℝ) :
    sectorDesorptionRate L (closedASEPStationary L 0) (openASEPLKBeta L 0 0 β) N = β := by
  rcases eq_or_lt_of_le hN with rfl | hlt
  · rw [sectorDesorptionRate_openASEPLK_zero_self hL, zero_mul, zero_add]
  · rw [sectorDesorptionRate_openASEPLK_zero_of_lt hL h1 (by omega), zero_mul, zero_add]

/-- At $q = 0$, the unnormalized $N$-particle sector weight $p_N$ of the open ASEP ($2 \le L$,
$N \le L$, $\beta \ne 0$) is $(\alpha / \beta)^N$. -/
theorem sectorWeight_openASEP_zero {L N : ℕ} (hL : 2 ≤ L) (hN : N ≤ L)
    {α β : ℝ} (hβ : β ≠ 0) :
    sectorWeight L (closedASEPStationary L 0)
      (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) N = (α / β) ^ N := by
  induction N with
  | zero => simp
  | succ K ih =>
    have hKL : K < L := Nat.lt_of_succ_le hN
    have h1 : 1 ≤ K + 1 := Nat.succ_pos K
    have hB :
        sectorDesorptionRate L (closedASEPStationary L 0) (openASEPLKBeta L 0 0 β) (K + 1) ≠ 0 := by
      rw [sectorDesorptionRate_openASEP_zero hL h1 hN]
      exact hβ
    have hrec := sectorDesorptionRate_mul_sectorWeight L (closedASEPStationary L 0)
      (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) h1 hB
    rw [Nat.add_sub_cancel, sectorDesorptionRate_openASEP_zero hL h1 hN,
      sectorAdsorptionRate_openASEP_zero_self hL,
      sectorAdsorptionRate_openASEP_zero_of_lt hL hKL, sub_zero, ih (Nat.le_of_lt hKL)] at hrec
    rw [pow_succ]
    apply mul_left_cancel₀ hβ
    rw [hrec]
    calc
      α * (α / β) ^ K = (α / β) ^ K * (β * (α / β)) := by
        rw [mul_div_cancel₀ α hβ, mul_comm]
      _ = β * ((α / β) ^ K * (α / β)) := by ring

/-- Ratio-of-sums formula for the single-site particle number density $\langle \tau_i \rangle$ in
the leading-order stationary state of the open ASEP at $q = 0$ ($2 \le L$, $\beta \ne 0$). -/
theorem siteOccupation_openASEP_zero_eq_div_sum {L : ℕ} (hL : 2 ≤ L) {α β : ℝ} (hβ : β ≠ 0)
    (i : Fin L) :
    siteOccupation i
      (leadingStationaryState L (closedASEPStationary L 0)
        (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β)) =
      (∑ N ∈ Finset.Icc (L - i.1) L, (α / β) ^ N) /
        (∑ N ∈ Finset.range (L + 1), (α / β) ^ N) := by
  rw [siteOccupation_leadingStationaryState_closedASEP_zero]
  congr 1
  · refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [Finset.mem_Icc] at hN
    exact sectorWeight_openASEP_zero hL hN.2 hβ
  · refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [Finset.mem_range] at hN
    exact sectorWeight_openASEP_zero hL (Nat.le_of_lt_succ hN) hβ

private theorem geom_sum_Icc_of_ne_one {r : ℝ} (hr : r ≠ 1) {a b : ℕ} (hab : a ≤ b + 1) :
    (∑ N ∈ Finset.Icc a b, r ^ N) = (r ^ a - r ^ (b + 1)) / (1 - r) := by
  have hsplit :
      (∑ N ∈ Finset.range a, r ^ N) + (∑ N ∈ Finset.Icc a b, r ^ N) =
        ∑ N ∈ Finset.range (b + 1), r ^ N := by
    have hIco : Finset.Icc a b = Finset.Ico a (b + 1) := rfl
    rw [hIco, Finset.sum_range_add_sum_Ico _ hab]
  have hsum_a : (∑ N ∈ Finset.range a, r ^ N) = (1 - r ^ a) / (1 - r) := by
    rw [geom_sum_eq hr, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hsum_b : (∑ N ∈ Finset.range (b + 1), r ^ N) = (1 - r ^ (b + 1)) / (1 - r) := by
    rw [geom_sum_eq hr, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [eq_sub_of_add_eq' hsplit, hsum_a, hsum_b]
  ring

/-- Closed geometric-series formula for the single-site particle number density
$\langle \tau_i \rangle$ of the open ASEP at $q = 0$ when $\alpha / \beta \ne 1$ ($2 \le L$,
$\beta \ne 0$). -/
theorem siteOccupation_openASEP_zero {L : ℕ} (hL : 2 ≤ L) {α β : ℝ} (hβ : β ≠ 0)
    (hr : α / β ≠ 1) (i : Fin L) :
    siteOccupation i
      (leadingStationaryState L (closedASEPStationary L 0)
        (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β)) =
      ((α / β) ^ (L - i.1) - (α / β) ^ (L + 1)) / (1 - (α / β) ^ (L + 1)) := by
  rw [siteOccupation_openASEP_zero_eq_div_sum hL hβ i]
  have h1r : 1 - α / β ≠ 0 := sub_ne_zero.mpr hr.symm
  have hnum := geom_sum_Icc_of_ne_one hr (by omega : L - i.1 ≤ L + 1)
  have hden :
      (∑ N ∈ Finset.range (L + 1), (α / β) ^ N) =
        (1 - (α / β) ^ (L + 1)) / (1 - α / β) := by
    rw [geom_sum_eq hr, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hnum, hden, div_div_div_cancel_right₀ h1r]

/-- Linear coexistence-phase formula $\langle \tau_i \rangle = (i + 1) / (L + 1)$ for the
single-site particle number density of the open ASEP at $q = 0$ when $\alpha / \beta = 1$
($2 \le L$, $\beta \ne 0$). -/
theorem siteOccupation_openASEP_zero_of_eq {L : ℕ} (hL : 2 ≤ L) {α β : ℝ} (hβ : β ≠ 0)
    (hr : α / β = 1) (i : Fin L) :
    siteOccupation i
      (leadingStationaryState L (closedASEPStationary L 0)
        (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β)) =
      ((i.1 + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) := by
  rw [siteOccupation_openASEP_zero_eq_div_sum hL hβ i, hr]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, Finset.card_range, nsmul_eq_mul, mul_one]
  have hcard : L + 1 - (L - i.1) = i.1 + 1 := by
    have hi := i.2
    omega
  rw [hcard]

/-- Analytic single-site density profile function for the open ASEP at $q = 0$ as a function of
the control ratio $r = \alpha / \beta$, chain length $L$, and 0-indexed site $i$. -/
def openASEPDensityZero (r : ℝ) (L idx : ℕ) : ℝ :=
  if r = 1 then ((idx + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
  else (r ^ (L - idx) - r ^ (L + 1)) / (1 - r ^ (L + 1))

theorem openASEPDensityZero_def (r : ℝ) (L idx : ℕ) :
    openASEPDensityZero r L idx =
      if r = 1 then ((idx + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
      else (r ^ (L - idx) - r ^ (L + 1)) / (1 - r ^ (L + 1)) := rfl

@[simp, grind =]
theorem openASEPDensityZero_one (L idx : ℕ) :
    openASEPDensityZero 1 L idx = ((idx + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) := by
  simp [openASEPDensityZero_def]

theorem openASEPDensityZero_of_ne_one {r : ℝ} (hr : r ≠ 1) (L idx : ℕ) :
    openASEPDensityZero r L idx = (r ^ (L - idx) - r ^ (L + 1)) / (1 - r ^ (L + 1)) := by
  simp [openASEPDensityZero_def, hr]

/-- The single-site particle number density of the leading-order stationary state of the open ASEP
at $q = 0$ ($2 \le L$, $\beta \ne 0$) equals `openASEPDensityZero (α / β) L i.1`. -/
theorem siteOccupation_openASEP_zero_eq_openASEPDensityZero {L : ℕ} (hL : 2 ≤ L)
    {α β : ℝ} (hβ : β ≠ 0) (i : Fin L) :
    siteOccupation i
      (leadingStationaryState L (closedASEPStationary L 0)
        (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β)) =
      openASEPDensityZero (α / β) L i.1 := by
  by_cases hr : α / β = 1
  · rw [siteOccupation_openASEP_zero_of_eq hL hβ hr i, hr, openASEPDensityZero_one]
  · rw [siteOccupation_openASEP_zero hL hβ hr i, openASEPDensityZero_of_ne_one hr]

/-- Thermodynamic limit of the open ASEP density profile in the low-density phase ($0 \le r < 1$)
at fixed distance $k$ from the right boundary:
$\lim_{L \to \infty} (r^k - r^{L+1}) / (1 - r^{L+1}) = r^k$. -/
theorem tendsto_openASEPDensityZero_lowDensity_boundary {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (k : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ (r ^ k - r ^ (L + 1)) / (1 - r ^ (L + 1)))
      Filter.atTop (nhds (r ^ k)) := by
  have hpow : Filter.Tendsto (fun L : ℕ ↦ r ^ (L + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
  have hnum : Filter.Tendsto (fun L : ℕ ↦ r ^ k - r ^ (L + 1)) Filter.atTop (nhds (r ^ k - 0)) :=
    (tendsto_const_nhds (x := r ^ k)).sub hpow
  have hden : Filter.Tendsto (fun L : ℕ ↦ 1 - r ^ (L + 1)) Filter.atTop (nhds (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have hq := hnum.div hden (by norm_num)
  rwa [sub_zero, sub_zero, div_one] at hq

/-- Thermodynamic limit of the open ASEP density profile in the low-density phase ($0 \le r < 1$)
in the bulk region ($L - i(L) \to \infty$ as $L \to \infty$): the particle density converges to
$0$. -/
theorem tendsto_openASEPDensityZero_lowDensity_bulk {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {idx : ℕ → ℕ} (hbulk : Filter.Tendsto (fun L ↦ L - idx L) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun L : ℕ ↦ (r ^ (L - idx L) - r ^ (L + 1)) / (1 - r ^ (L + 1)))
      Filter.atTop (nhds 0) := by
  have hpow1 : Filter.Tendsto (fun L : ℕ ↦ r ^ (L - idx L)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hbulk
  have hpow2 : Filter.Tendsto (fun L : ℕ ↦ r ^ (L + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
  have hnum : Filter.Tendsto (fun L : ℕ ↦ r ^ (L - idx L) - r ^ (L + 1))
      Filter.atTop (nhds (0 - 0)) := hpow1.sub hpow2
  have hden : Filter.Tendsto (fun L : ℕ ↦ 1 - r ^ (L + 1)) Filter.atTop (nhds (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hpow2
  have hq := hnum.div hden (by norm_num)
  rwa [sub_self, sub_zero, zero_div] at hq

/-- Thermodynamic limit of the open ASEP density profile in the coexistence phase ($r = 1$) along
any macroscopic coordinate $(i(L) + 1) / (L + 1) \to x$. -/
theorem tendsto_openASEPDensityZero_coexistence {idx : ℕ → ℕ} {x : ℝ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ ((idx L + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ))
      Filter.atTop (nhds x)) :
    Filter.Tendsto (fun L : ℕ ↦ openASEPDensityZero 1 L (idx L)) Filter.atTop (nhds x) := by
  simpa [openASEPDensityZero_one] using hx

/-- Thermodynamic limit of the open ASEP density profile in the high-density phase ($r > 1$) at a
fixed 1-indexed site $m \ge 1$ from the left boundary:
$\lim_{L \to \infty} (r^{L - (m - 1)} - r^{L+1}) / (1 - r^{L+1}) = 1 - r^{-m}$. -/
theorem tendsto_openASEPDensityZero_highDensity_boundary {r : ℝ} (hr1 : 1 < r)
    (m : ℕ) (hm : 1 ≤ m) :
    Filter.Tendsto (fun L : ℕ ↦ (r ^ (L - (m - 1)) - r ^ (L + 1)) / (1 - r ^ (L + 1)))
      Filter.atTop (nhds (1 - r ^ (-(m : ℤ)))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_ne : r ≠ 0 := hr0.ne'
  have hrinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  have hrinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hpow : Filter.Tendsto (fun L : ℕ ↦ (r⁻¹) ^ (L + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hrinv0 hrinv1).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim :
      Filter.Tendsto (fun L : ℕ ↦ (1 - (r⁻¹) ^ m) / (1 - (r⁻¹) ^ (L + 1)))
        Filter.atTop (nhds (1 - r ^ (-(m : ℤ)))) := by
    have hden : Filter.Tendsto (fun L : ℕ ↦ 1 - (r⁻¹) ^ (L + 1)) Filter.atTop (nhds (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    have hq := (tendsto_const_nhds (x := 1 - (r⁻¹) ^ m)).div hden (by norm_num)
    have htarget : (1 - (r⁻¹) ^ m) / (1 - 0) = 1 - r ^ (-(m : ℤ)) := by
      rw [sub_zero, div_one, inv_pow, ← zpow_natCast, ← zpow_neg]
    rwa [htarget] at hq
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (m - 1)] with L hLm
  have hL1 : L + 1 = (L - (m - 1)) + m := by omega
  have hrm : (r⁻¹) ^ m * r ^ (L + 1) = r ^ (L - (m - 1)) := by
    rw [hL1, pow_add r (L - (m - 1)) m, mul_comm (r ^ (L - (m - 1))), ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hr_ne, one_pow, one_mul]
  have hrL : (r⁻¹) ^ (L + 1) * r ^ (L + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr_ne, one_pow]
  have hnum_eq : (1 - (r⁻¹) ^ m) * (-r ^ (L + 1)) = r ^ (L - (m - 1)) - r ^ (L + 1) := by
    calc
      (1 - (r⁻¹) ^ m) * (-r ^ (L + 1))
        = (r⁻¹) ^ m * r ^ (L + 1) - r ^ (L + 1) := by ring
      _ = r ^ (L - (m - 1)) - r ^ (L + 1) := by rw [hrm]
  have hden_eq : (1 - (r⁻¹) ^ (L + 1)) * (-r ^ (L + 1)) = 1 - r ^ (L + 1) := by
    calc
      (1 - (r⁻¹) ^ (L + 1)) * (-r ^ (L + 1))
        = (r⁻¹) ^ (L + 1) * r ^ (L + 1) - r ^ (L + 1) := by ring
      _ = 1 - r ^ (L + 1) := by rw [hrL]
  have hne : -r ^ (L + 1) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero (L + 1) hr_ne)
  rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hne]

/-- Thermodynamic limit of the open ASEP density profile in the high-density phase ($r > 1$) in
the bulk region ($i(L) \le L$ and $i(L) \to \infty$ as $L \to \infty$): the particle density
converges to $1$. -/
theorem tendsto_openASEPDensityZero_highDensity_bulk {r : ℝ} (hr1 : 1 < r)
    {idx : ℕ → ℕ} (hle : ∀ L, idx L ≤ L)
    (hbulk : Filter.Tendsto idx Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun L : ℕ ↦ (r ^ (L - idx L) - r ^ (L + 1)) / (1 - r ^ (L + 1)))
      Filter.atTop (nhds 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_ne : r ≠ 0 := hr0.ne'
  have hrinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  have hrinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hpow1 : Filter.Tendsto (fun L : ℕ ↦ (r⁻¹) ^ (idx L + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hrinv0 hrinv1).comp
      ((Filter.tendsto_add_atTop_nat 1).comp hbulk)
  have hpow2 : Filter.Tendsto (fun L : ℕ ↦ (r⁻¹) ^ (L + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hrinv0 hrinv1).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim :
      Filter.Tendsto (fun L : ℕ ↦ (1 - (r⁻¹) ^ (idx L + 1)) / (1 - (r⁻¹) ^ (L + 1)))
        Filter.atTop (nhds 1) := by
    have hnum : Filter.Tendsto (fun L : ℕ ↦ 1 - (r⁻¹) ^ (idx L + 1)) Filter.atTop (nhds (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hpow1
    have hden : Filter.Tendsto (fun L : ℕ ↦ 1 - (r⁻¹) ^ (L + 1)) Filter.atTop (nhds (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hpow2
    have hq := hnum.div hden (by norm_num)
    rwa [sub_zero, div_one] at hq
  refine hlim.congr fun L ↦ ?_
  have hL1 : L + 1 = (L - idx L) + (idx L + 1) := by
    have h := hle L
    omega
  have hr_idx : (r⁻¹) ^ (idx L + 1) * r ^ (L + 1) = r ^ (L - idx L) := by
    rw [hL1, pow_add r (L - idx L) (idx L + 1), mul_comm (r ^ (L - idx L)), ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hr_ne, one_pow, one_mul]
  have hrL : (r⁻¹) ^ (L + 1) * r ^ (L + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr_ne, one_pow]
  have hnum_eq : (1 - (r⁻¹) ^ (idx L + 1)) * (-r ^ (L + 1)) = r ^ (L - idx L) - r ^ (L + 1) := by
    calc
      (1 - (r⁻¹) ^ (idx L + 1)) * (-r ^ (L + 1))
        = (r⁻¹) ^ (idx L + 1) * r ^ (L + 1) - r ^ (L + 1) := by ring
      _ = r ^ (L - idx L) - r ^ (L + 1) := by rw [hr_idx]
  have hden_eq : (1 - (r⁻¹) ^ (L + 1)) * (-r ^ (L + 1)) = 1 - r ^ (L + 1) := by
    calc
      (1 - (r⁻¹) ^ (L + 1)) * (-r ^ (L + 1))
        = (r⁻¹) ^ (L + 1) * r ^ (L + 1) - r ^ (L + 1) := by ring
      _ = 1 - r ^ (L + 1) := by rw [hrL]
  have hne : -r ^ (L + 1) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero (L + 1) hr_ne)
  rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hne]

/-! ### Open ASEP-LK at $q = 0$: Pochhammer representation, bulk ratio, and boundary discrepancy -/

private theorem ascPochhammer_eval_eq_prod (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval x = ∏ k ∈ Finset.range n, (x + (k : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Product representation of the $N$-particle sector weight $p_N$ of the open ASEP-LK at $q = 0$
for $2 \le L$ and $1 \le N \le L - 1$, separating the $i = 1$ boundary factor
$(\alpha + a(L - 2)) / \beta$ from the interior product over $1 \le k \le N - 1$. -/
theorem sectorWeight_openASEPLK_zero_eq_mul_prod {L N : ℕ} (hL : 2 ≤ L)
    (h1 : 1 ≤ N) (hN : N ≤ L - 1) (α a b β : ℝ) :
    sectorWeight L (closedASEPStationary L 0)
      (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) N =
      ((α + a * ((L : ℝ) - 2)) / β) *
        ∏ k ∈ Finset.Icc 1 (N - 1),
          ((α + a * ((L : ℝ) - 1 - (k : ℝ))) / (β + b * (k : ℝ))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h1
  clear h1
  rw [add_tsub_cancel_left]
  induction M with
  | zero =>
    simp only [add_zero, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.prod_empty, mul_one,
      sectorWeight_def, Finset.Icc_self, Finset.prod_singleton, Nat.sub_self,
      sectorAdsorptionRate_openASEPLK_zero_self hL, sectorAdsorptionRate_zero, sub_zero,
      sectorDesorptionRate_openASEPLK_zero_of_lt hL le_rfl hN]
    ring_nf
  | succ K ih =>
    have hK_le : 1 + K ≤ L - 1 := by omega
    have hK1 : 1 ≤ 1 + K := by omega
    have hsucc : 1 + (K + 1) = (1 + K) + 1 := by omega
    rw [hsucc, sectorWeight_succ, ih hK_le,
      sectorAdsorptionRate_openASEPLK_zero_self hL,
      sectorAdsorptionRate_openASEPLK_zero_of_lt hL hK1 hK_le,
      sectorDesorptionRate_openASEPLK_zero_of_lt hL (by omega) (by omega),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), mul_assoc]
    congr 2
    push_cast
    ring_nf

private theorem prod_range_of_pos {N : ℕ} (h1 : 1 ≤ N) (f : ℕ → ℝ) :
    (∏ k ∈ Finset.range N, f k) = f 0 * ∏ k ∈ Finset.Icc 1 (N - 1), f k := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [add_tsub_cancel_left, add_comm 1 M, Finset.prod_range_succ', mul_comm]
  congr 1
  have hIcc : Finset.Icc 1 M = Finset.image (fun k ↦ k + 1) (Finset.range M) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun _ ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨j, _, rfl⟩; omega⟩
  rw [hIcc, Finset.prod_image (fun _ _ _ _ hxy ↦ Nat.succ.inj hxy)]

private theorem neg_pow_mul_ascPochhammer_openASEPLK {L N : ℕ} (h1 : 1 ≤ N)
    {α a : ℝ} (ha : a ≠ 0) :
    (-a) ^ N * (ascPochhammer ℝ N).eval (-(L : ℝ) - α / a + 1) =
      (α + a * ((L : ℝ) - 1)) *
        ∏ k ∈ Finset.Icc 1 (N - 1), (α + a * ((L : ℝ) - 1 - (k : ℝ))) := by
  have hpow : (-a) ^ N = ∏ _k ∈ Finset.range N, (-a) := by simp
  rw [ascPochhammer_eval_eq_prod, hpow, ← Finset.prod_mul_distrib]
  have hcongr :
      (∏ k ∈ Finset.range N, -a * (-(L : ℝ) - α / a + 1 + (k : ℝ))) =
      ∏ k ∈ Finset.range N, (α + a * ((L : ℝ) - 1 - (k : ℝ))) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hdiv : a * (α / a) = α := mul_div_cancel₀ α ha
    linear_combination hdiv
  rw [hcongr, prod_range_of_pos h1, Nat.cast_zero, sub_zero]

private theorem pow_mul_ascPochhammer_openASEPLK {N : ℕ} (h1 : 1 ≤ N)
    {b β : ℝ} (hb : b ≠ 0) :
    b ^ N * (ascPochhammer ℝ N).eval (β / b) =
      β * ∏ k ∈ Finset.Icc 1 (N - 1), (β + b * (k : ℝ)) := by
  have hpow : b ^ N = ∏ _k ∈ Finset.range N, b := by simp
  rw [ascPochhammer_eval_eq_prod, hpow, ← Finset.prod_mul_distrib]
  have hcongr :
      (∏ k ∈ Finset.range N, b * (β / b + (k : ℝ))) =
      ∏ k ∈ Finset.range N, (β + b * (k : ℝ)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hdiv : b * (β / b) = β := mul_div_cancel₀ β hb
    linear_combination hdiv
  rw [hcongr, prod_range_of_pos h1, Nat.cast_zero, mul_zero, add_zero]

/-- Repaired rising Pochhammer representation of the $N$-particle sector weight $p_N$ of the open
ASEP-LK at $q = 0$ for $2 \le L$ and $1 \le N \le L - 1$, using Mathlib's `ascPochhammer` and
including the $i = 1$ boundary factor $(\alpha + a(L - 2)) / (\alpha + a(L - 1))$ coming from
$A_0 = 0$. -/
theorem sectorWeight_openASEPLK_zero_eq_ascPochhammer {L N : ℕ} (hL : 2 ≤ L)
    (h1 : 1 ≤ N) (hN : N ≤ L - 1) {α a b β : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hαa : α + a * ((L : ℝ) - 1) ≠ 0) :
    sectorWeight L (closedASEPStationary L 0)
      (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) N =
      ((α + a * ((L : ℝ) - 2)) / (α + a * ((L : ℝ) - 1))) *
        ((-a / b) ^ N *
          ((ascPochhammer ℝ N).eval (-(L : ℝ) - α / a + 1) /
            (ascPochhammer ℝ N).eval (β / b))) := by
  rw [sectorWeight_openASEPLK_zero_eq_mul_prod hL h1 hN, div_pow, div_mul_div_comm,
    neg_pow_mul_ascPochhammer_openASEPLK h1 ha,
    pow_mul_ascPochhammer_openASEPLK h1 hb,
    Finset.prod_div_distrib, ← div_mul_div_comm, ← mul_assoc, div_mul_div_cancel₀ hαa]

/-- Repaired rising Pochhammer representation of the top-sector weight $p_L$ of the open ASEP-LK at
$q = 0$ for $2 \le L$, carrying both the $i = 1$ boundary factor
$(\alpha + a(L - 2)) / (\alpha + a(L - 1))$ and the $N = L$ boundary factor
$(\beta + b(L - 1)) / (\beta + b(L - 2))$ coming from $B_L = \beta + b(L - 2)$. -/
theorem sectorWeight_openASEPLK_zero_top_eq_ascPochhammer {L : ℕ} (hL : 2 ≤ L)
    {α a b β : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hαa : α + a * ((L : ℝ) - 1) ≠ 0)
    (hβb : β + b * ((L : ℝ) - 1) ≠ 0) :
    sectorWeight L (closedASEPStationary L 0)
      (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) L =
      ((α + a * ((L : ℝ) - 2)) / (α + a * ((L : ℝ) - 1))) *
        ((β + b * ((L : ℝ) - 1)) / (β + b * ((L : ℝ) - 2))) *
          ((-a / b) ^ L *
            ((ascPochhammer ℝ L).eval (-(L : ℝ) - α / a + 1) /
              (ascPochhammer ℝ L).eval (β / b))) := by
  have hL1 : (L - 1) + 1 = L := by omega
  have h1 : 1 ≤ L - 1 := by omega
  have hstep := sectorWeight_succ L (closedASEPStationary L 0)
    (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) (L - 1)
  rw [hL1] at hstep
  rw [hstep, sectorWeight_openASEPLK_zero_eq_ascPochhammer hL h1 le_rfl ha hb hαa,
    sectorAdsorptionRate_openASEPLK_zero_self hL,
    sectorAdsorptionRate_openASEPLK_zero_of_lt hL h1 le_rfl,
    sectorDesorptionRate_openASEPLK_zero_self hL]
  have hpow : (-a / b) ^ L = (-a / b) ^ (L - 1) * (-a / b) := by
    simpa [hL1] using pow_succ (-a / b) (L - 1)
  have hp1 : (ascPochhammer ℝ L).eval (-(L : ℝ) - α / a + 1) =
      (ascPochhammer ℝ (L - 1)).eval (-(L : ℝ) - α / a + 1) *
        (-(L : ℝ) - α / a + 1 + ((L - 1 : ℕ) : ℝ)) := by
    simpa [hL1] using ascPochhammer_succ_eval (S := ℝ) (L - 1) (-(L : ℝ) - α / a + 1)
  have hp2 : (ascPochhammer ℝ L).eval (β / b) =
      (ascPochhammer ℝ (L - 1)).eval (β / b) * (β / b + ((L - 1 : ℕ) : ℝ)) := by
    simpa [hL1] using ascPochhammer_succ_eval (S := ℝ) (L - 1) (β / b)
  rw [hpow, hp1, hp2]
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ L)
  have hnum_step : (-a) * (-(L : ℝ) - α / a + 1 + ((L - 1 : ℕ) : ℝ)) = α := by
    rw [hcast]
    have hdiv : a * (α / a) = α := mul_div_cancel₀ α ha
    linear_combination hdiv
  have hden_step : b * (β / b + ((L - 1 : ℕ) : ℝ)) = β + b * ((L : ℝ) - 1) := by
    rw [hcast]
    have hdiv : b * (β / b) = β := mul_div_cancel₀ β hb
    linear_combination hdiv
  have hfactor :
      (-a / b) * ((-(L : ℝ) - α / a + 1 + ((L - 1 : ℕ) : ℝ)) /
        (β / b + ((L - 1 : ℕ) : ℝ))) = α / (β + b * ((L : ℝ) - 1)) := by
    rw [div_mul_div_comm, hnum_step, hden_step]
  have hlast :
      ((β + b * ((L : ℝ) - 1)) / (β + b * ((L : ℝ) - 2))) * (α / (β + b * ((L : ℝ) - 1))) =
        α / (β + b * ((L : ℝ) - 2)) := by
    rw [mul_comm, div_mul_div_cancel₀ hβb]
  have hdiff : α + a * ((L : ℝ) - 2) - a * (((L - 1 : ℕ) : ℝ) - 1) = α := by
    rw [hcast]; ring
  rw [hdiff, show b * ((L : ℝ) - 2) + β = β + b * ((L : ℝ) - 2) by ring]
  calc
    (α + a * ((L : ℝ) - 2)) / (α + a * ((L : ℝ) - 1)) *
        ((-a / b) ^ (L - 1) *
          ((ascPochhammer ℝ (L - 1)).eval (-(L : ℝ) - α / a + 1) /
            (ascPochhammer ℝ (L - 1)).eval (β / b))) *
        (α / (β + b * ((L : ℝ) - 2)))
      = (α + a * ((L : ℝ) - 2)) / (α + a * ((L : ℝ) - 1)) *
          ((-a / b) ^ (L - 1) *
            ((ascPochhammer ℝ (L - 1)).eval (-(L : ℝ) - α / a + 1) /
              (ascPochhammer ℝ (L - 1)).eval (β / b))) *
          (((β + b * ((L : ℝ) - 1)) / (β + b * ((L : ℝ) - 2))) *
            (α / (β + b * ((L : ℝ) - 1)))) := by rw [hlast]
    _ = (α + a * ((L : ℝ) - 2)) / (α + a * ((L : ℝ) - 1)) *
          ((β + b * ((L : ℝ) - 1)) / (β + b * ((L : ℝ) - 2))) *
          (((-a / b) ^ (L - 1) * (-a / b)) *
            (((ascPochhammer ℝ (L - 1)).eval (-(L : ℝ) - α / a + 1) /
              (ascPochhammer ℝ (L - 1)).eval (β / b)) *
              ((-(L : ℝ) - α / a + 1 + ((L - 1 : ℕ) : ℝ)) /
                (β / b + ((L - 1 : ℕ) : ℝ))))) := by
        rw [← hfactor]; ring
    _ = (α + a * ((L : ℝ) - 2)) / (α + a * ((L : ℝ) - 1)) *
          ((β + b * ((L : ℝ) - 1)) / (β + b * ((L : ℝ) - 2))) *
          (((-a / b) ^ (L - 1) * (-a / b)) *
            (((ascPochhammer ℝ (L - 1)).eval (-(L : ℝ) - α / a + 1) *
                (-(L : ℝ) - α / a + 1 + ((L - 1 : ℕ) : ℝ))) /
              ((ascPochhammer ℝ (L - 1)).eval (β / b) *
                (β / b + ((L - 1 : ℕ) : ℝ))))) := by
        congr 1; congr 1; rw [div_mul_div_comm]

/-- Bulk step relation $p_{N+1} = p_N \frac{\alpha + a(L - N - 1)}{\beta + b N}$ for the open
ASEP-LK at $q = 0$ when $2 \le L$ and $1 \le N \le L - 2$, in which the $i = 1$ boundary prefactor
cancels. -/
theorem sectorWeight_openASEPLK_zero_succ {L N : ℕ} (hL : 2 ≤ L)
    (h1 : 1 ≤ N) (hN : N ≤ L - 2) (α a b β : ℝ) :
    sectorWeight L (closedASEPStationary L 0)
      (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) (N + 1) =
      sectorWeight L (closedASEPStationary L 0)
        (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) N *
        ((α + a * ((L : ℝ) - (N : ℝ) - 1)) / (β + b * (N : ℝ))) := by
  rw [sectorWeight_succ,
    sectorAdsorptionRate_openASEPLK_zero_self hL,
    sectorAdsorptionRate_openASEPLK_zero_of_lt hL h1 (by omega),
    sectorDesorptionRate_openASEPLK_zero_of_lt hL (by omega) (by omega)]
  congr 1
  push_cast
  ring_nf

/-- Concrete counterexample on `StateSpace 3` at $L = 3, N = 1, q = 0, \alpha = a = b = \beta = 1$:
the actual sector weight $p_1 = (A_3 - A_0) / B_1$ equals $2$, whereas the unadjusted rising
Pochhammer expression $(-a/b)^1 (-L - \alpha/a + 1)_1 / (\beta/b)_1$ evaluates to $3$. -/
theorem openASEPLK_sectorWeight_zero_counterexample :
    sectorWeight 3 (closedASEPStationary 3 0)
      (openASEPLKAlpha 3 1 1 0) (openASEPLKBeta 3 0 1 1) 1 = 2 ∧
    ((-(1 : ℝ) / 1) ^ (1 : ℕ) *
      ((ascPochhammer ℝ 1).eval (-(3 : ℝ) - 1 / 1 + 1) /
        (ascPochhammer ℝ 1).eval (1 / 1))) = 3 ∧
    sectorWeight 3 (closedASEPStationary 3 0)
      (openASEPLKAlpha 3 1 1 0) (openASEPLKBeta 3 0 1 1) 1 ≠
      ((-(1 : ℝ) / 1) ^ (1 : ℕ) *
        ((ascPochhammer ℝ 1).eval (-(3 : ℝ) - 1 / 1 + 1) /
          (ascPochhammer ℝ 1).eval (1 / 1))) := by
  have h1 :
      sectorWeight 3 (closedASEPStationary 3 0)
        (openASEPLKAlpha 3 1 1 0) (openASEPLKBeta 3 0 1 1) 1 = 2 := by
    rw [sectorWeight_openASEPLK_zero_eq_mul_prod (by omega) le_rfl (by omega)]
    norm_num
  have h2 :
      ((-(1 : ℝ) / 1) ^ (1 : ℕ) *
        ((ascPochhammer ℝ 1).eval (-(3 : ℝ) - 1 / 1 + 1) /
          (ascPochhammer ℝ 1).eval (1 / 1))) = 3 := by
    simp only [ascPochhammer_one, Polynomial.eval_X]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-! ### Open ASEP-LK thermodynamic scaling and domain-wall phase diagram -/

/-- Asymptotic consecutive sector-weight ratio
$(\Omega_a x + \alpha) / (\Omega_b (1 - x) + \beta)$ of the open ASEP-LK in the thermodynamic
scaling limit $L \to \infty$ with $x = i / L$, $\Omega_a = a L$, and $\Omega_b = b L$. -/
def openASEPLKAsymptoticRatio (Ωa Ωb α β x : ℝ) : ℝ :=
  (Ωa * x + α) / (Ωb * (1 - x) + β)

theorem openASEPLKAsymptoticRatio_def (Ωa Ωb α β x : ℝ) :
    openASEPLKAsymptoticRatio Ωa Ωb α β x = (Ωa * x + α) / (Ωb * (1 - x) + β) := rfl

/-- Macroscopic domain-wall (shock) position
$x_d = (\Omega_b - \alpha + \beta) / (\Omega_a + \Omega_b)$ separating the low-density region
($x < x_d$) from the high-density region ($x > x_d$) in the open ASEP-LK. -/
def domainWallPos (Ωa Ωb α β : ℝ) : ℝ :=
  (Ωb - α + β) / (Ωa + Ωb)

theorem domainWallPos_def (Ωa Ωb α β : ℝ) :
    domainWallPos Ωa Ωb α β = (Ωb - α + β) / (Ωa + Ωb) := rfl

/-- Closed-form sector adsorption rate expression
$A_n = \frac{a(n - 1) + a q^n + (\alpha - a) q^{L - n} + (a - \alpha - a n) q^L}{1 - q^L}$ for the
open ASEP-LK with general hopping asymmetry $q$. -/
def openASEPLKAdsorptionFormula (L : ℕ) (q α a : ℝ) (n : ℕ) : ℝ :=
  (a * ((n : ℝ) - 1) + a * q ^ n + (α - a) * q ^ (L - n) +
    (a - α - a * (n : ℝ)) * q ^ L) / (1 - q ^ L)

theorem openASEPLKAdsorptionFormula_def (L : ℕ) (q α a : ℝ) (n : ℕ) :
    openASEPLKAdsorptionFormula L q α a n =
      (a * ((n : ℝ) - 1) + a * q ^ n + (α - a) * q ^ (L - n) +
        (a - α - a * (n : ℝ)) * q ^ L) / (1 - q ^ L) := rfl

/-- Closed-form sector desorption rate expression
$B_n = \frac{b(n - 1) + \beta + (b - \beta) q^n - b q^{L - n} + (b - b n) q^L}{1 - q^L}$ for the
open ASEP-LK with general hopping asymmetry $q$. -/
def openASEPLKDesorptionFormula (L : ℕ) (q b β : ℝ) (n : ℕ) : ℝ :=
  (b * ((n : ℝ) - 1) + β + (b - β) * q ^ n - b * q ^ (L - n) +
    (b - b * (n : ℝ)) * q ^ L) / (1 - q ^ L)

theorem openASEPLKDesorptionFormula_def (L : ℕ) (q b β : ℝ) (n : ℕ) :
    openASEPLKDesorptionFormula L q b β n =
      (b * ((n : ℝ) - 1) + β + (b - β) * q ^ n - b * q ^ (L - n) +
        (b - b * (n : ℝ)) * q ^ L) / (1 - q ^ L) := rfl

/-- At $q = 0$, `openASEPLKAdsorptionFormula L 0 α a N` agrees with
`sectorAdsorptionRate L (closedASEPStationary L 0) (openASEPLKAlpha L α a 0) N` for all
$1 \le N \le L$ ($2 \le L$). -/
theorem openASEPLKAdsorptionFormula_zero_eq_sectorAdsorptionRate {L N : ℕ} (hL : 2 ≤ L)
    (h1 : 1 ≤ N) (hN : N ≤ L) (α a : ℝ) :
    openASEPLKAdsorptionFormula L 0 α a N =
      sectorAdsorptionRate L (closedASEPStationary L 0) (openASEPLKAlpha L α a 0) N := by
  have hL0 : L ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  rcases eq_or_lt_of_le hN with rfl | hlt
  · rw [sectorAdsorptionRate_openASEPLK_zero_self hL, openASEPLKAdsorptionFormula_def,
      Nat.sub_self, pow_zero, zero_pow hL0]
    ring
  · have hLN0 : L - N ≠ 0 := by omega
    rw [sectorAdsorptionRate_openASEPLK_zero_of_lt hL h1 (by omega),
      openASEPLKAdsorptionFormula_def, zero_pow hN0, zero_pow hLN0, zero_pow hL0]
    ring

/-- At $q = 0$, `openASEPLKDesorptionFormula L 0 b β N` agrees with
`sectorDesorptionRate L (closedASEPStationary L 0) (openASEPLKBeta L 0 b β) N` for all
$1 \le N \le L$ ($2 \le L$). -/
theorem openASEPLKDesorptionFormula_zero_eq_sectorDesorptionRate {L N : ℕ} (hL : 2 ≤ L)
    (h1 : 1 ≤ N) (hN : N ≤ L) (b β : ℝ) :
    openASEPLKDesorptionFormula L 0 b β N =
      sectorDesorptionRate L (closedASEPStationary L 0) (openASEPLKBeta L 0 b β) N := by
  have hL0 : L ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  rcases eq_or_lt_of_le hN with rfl | hlt
  · rw [sectorDesorptionRate_openASEPLK_zero_self hL, openASEPLKDesorptionFormula_def,
      Nat.sub_self, pow_zero, zero_pow hL0]
    ring
  · have hLN0 : L - N ≠ 0 := by omega
    rw [sectorDesorptionRate_openASEPLK_zero_of_lt hL h1 (by omega),
      openASEPLKDesorptionFormula_def, zero_pow hN0, zero_pow hLN0, zero_pow hL0]
    ring

/-- At $q = 0$, for any interior site index $2 \le i \le L - 1$, the finite-$L$ step ratio
$(A_L - A_{L-i}) / B_{L-i+1}$ equals $(\alpha + a(i - 1)) / (\beta + b(L - i))$. -/
theorem openASEPLK_stepRatio_zero_eq {L i : ℕ} (hL : 2 ≤ L) (hi1 : 2 ≤ i) (hi2 : i ≤ L - 1)
    (α a b β : ℝ) :
    (sectorAdsorptionRate L (closedASEPStationary L 0) (openASEPLKAlpha L α a 0) L -
      sectorAdsorptionRate L (closedASEPStationary L 0) (openASEPLKAlpha L α a 0) (L - i)) /
      sectorDesorptionRate L (closedASEPStationary L 0) (openASEPLKBeta L 0 b β) (L - i + 1) =
      (α + a * ((i : ℝ) - 1)) / (β + b * ((L : ℝ) - (i : ℝ))) := by
  rw [sectorAdsorptionRate_openASEPLK_zero_self hL,
    sectorAdsorptionRate_openASEPLK_zero_of_lt hL (by omega) (by omega),
    sectorDesorptionRate_openASEPLK_zero_of_lt hL (by omega) (by omega)]
  have hsub : ((L - i : ℕ) : ℝ) = (L : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
  have hadd : ((L - i + 1 : ℕ) : ℝ) = (L : ℝ) - (i : ℝ) + 1 := by
    rw [Nat.cast_add, hsub, Nat.cast_one]
  rw [hsub, hadd]
  ring_nf

/-- Exact $O(L^{-1})$ algebraic decomposition of the $q = 0$ open ASEP-LK step ratio
$(A_L - A_{L-i}) / B_{L-i+1}$ at $i = x L$ under the thermodynamic scaling $a = \Omega_a / L$ and
$b = \Omega_b / L$. -/
theorem openASEPLK_stepRatio_zero_sub_asymptoticRatio {L : ℕ} (hL : L ≠ 0)
    {Ωa Ωb α β x : ℝ} (hden : Ωb * (1 - x) + β ≠ 0) :
    ((α + (Ωa / (L : ℝ)) * (x * (L : ℝ) - 1)) /
      (β + (Ωb / (L : ℝ)) * ((L : ℝ) - x * (L : ℝ)))) -
      openASEPLKAsymptoticRatio Ωa Ωb α β x =
      -(Ωa / ((L : ℝ) * (Ωb * (1 - x) + β))) := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [openASEPLKAsymptoticRatio_def]
  have hden_eq : β + (Ωb / (L : ℝ)) * ((L : ℝ) - x * (L : ℝ)) = Ωb * (1 - x) + β := by
    field_simp [hLR]; ring
  rw [hden_eq]; field_simp [hLR, hden]; ring

private theorem tendsto_const_div_natCast (c : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ c / (L : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c
  rw [mul_zero] at h1
  exact h1.congr fun L ↦ (div_eq_mul_inv c (L : ℝ)).symm

private theorem tendsto_sub_div_self {x : ℝ} {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x))
    (hLi : Filter.Tendsto (fun L : ℕ ↦ L - i L) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun L : ℕ ↦ ((L - i L : ℕ) : ℝ) / (L : ℝ))
      Filter.atTop (nhds (1 - x)) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hx).congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0, hLi.eventually_ge_atTop 1] with L hL hLi1
  have hle : i L ≤ L := by omega
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [Nat.cast_sub hle, sub_div, div_self hLR]

/-- Thermodynamic scaling limit of the $q = 0$ open ASEP-LK step ratio
$(A_L - A_{L - i(L)}) / B_{L - i(L) + 1}$ as $L \to \infty$ along $i(L) / L \to x$. -/
theorem tendsto_openASEPLK_stepRatio_zero {Ωa Ωb α β x : ℝ}
    (hden : Ωb * (1 - x) + β ≠ 0) {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        (α + (Ωa / (L : ℝ)) * ((i L : ℝ) - 1)) /
          (β + (Ωb / (L : ℝ)) * ((L : ℝ) - (i L : ℝ))))
      Filter.atTop
      (nhds (openASEPLKAsymptoticRatio Ωa Ωb α β x)) := by
  have hinv : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum_lim :
      Filter.Tendsto (fun L : ℕ ↦ α + Ωa * ((i L : ℝ) / (L : ℝ)) - Ωa * (L : ℝ)⁻¹)
        Filter.atTop (nhds (Ωa * x + α)) := by
    have h1 := ((tendsto_const_nhds (x := α)).add (hx.const_mul Ωa)).sub (hinv.const_mul Ωa)
    have heq : α + Ωa * x - Ωa * 0 = Ωa * x + α := by ring
    rwa [heq] at h1
  have hden_lim :
      Filter.Tendsto (fun L : ℕ ↦ β + Ωb * (1 - (i L : ℝ) / (L : ℝ)))
        Filter.atTop (nhds (Ωb * (1 - x) + β)) := by
    have h1 :=
      (tendsto_const_nhds (x := β)).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hx).const_mul Ωb)
    have heq : β + Ωb * (1 - x) = Ωb * (1 - x) + β := by ring
    rwa [heq] at h1
  refine (hnum_lim.div hden_lim hden).congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with L hL
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have hnum_eq :
      α + Ωa * ((i L : ℝ) / (L : ℝ)) - Ωa * (L : ℝ)⁻¹ =
        α + (Ωa / (L : ℝ)) * ((i L : ℝ) - 1) := by
    field_simp [hLR]; ring
  have hden_eq :
      β + Ωb * (1 - (i L : ℝ) / (L : ℝ)) =
        β + (Ωb / (L : ℝ)) * ((L : ℝ) - (i L : ℝ)) := by
    field_simp [hLR]
  dsimp; rw [hnum_eq, hden_eq]

/-- For $q^L \ne 1$, the top-sector adsorption formula `openASEPLKAdsorptionFormula L q α a L`
simplifies to $\alpha + a(L - 2)$. -/
theorem openASEPLKAdsorptionFormula_self {L : ℕ} {q : ℝ} (hq : q ^ L ≠ 1) (α a : ℝ) :
    openASEPLKAdsorptionFormula L q α a L = α + a * ((L : ℝ) - 2) := by
  have h1q : 1 - q ^ L ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [openASEPLKAdsorptionFormula_def, Nat.sub_self, pow_zero, div_eq_iff h1q]; ring

/-- Thermodynamic scaling limit of `openASEPLKAdsorptionFormula L q α (Ωa / L) L` as
$L \to \infty$ for $0 \le q < 1$. -/
theorem tendsto_openASEPLKAdsorptionFormula_top {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (Ωa α : ℝ) :
    Filter.Tendsto
      (fun L : ℕ ↦ openASEPLKAdsorptionFormula L q α (Ωa / (L : ℝ)) L)
      Filter.atTop (nhds (α + Ωa)) := by
  have hlim :
      Filter.Tendsto (fun L : ℕ ↦ α + Ωa - (2 * Ωa) / (L : ℝ))
        Filter.atTop (nhds (α + Ωa)) := by
    have h1 := (tendsto_const_nhds (x := α + Ωa)).sub (tendsto_const_div_natCast (2 * Ωa))
    rwa [sub_zero] at h1
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with L hL
  have hqL : q ^ L ≠ 1 := (pow_lt_one₀ hq0 hq1 hL).ne
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [openASEPLKAdsorptionFormula_self hqL]; field_simp [hLR]; ring

/-- Thermodynamic scaling limit of the bulk adsorption rate
`openASEPLKAdsorptionFormula L q α (Ωa / L) (L - i(L))` as $L \to \infty$ for $0 \le q < 1$ when
$i(L) / L \to x$, $i(L) \to \infty$, and $L - i(L) \to \infty$. -/
theorem tendsto_openASEPLKAdsorptionFormula_bulk {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (Ωa α x : ℝ) {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x))
    (hi : Filter.Tendsto i Filter.atTop Filter.atTop)
    (hLi : Filter.Tendsto (fun L : ℕ ↦ L - i L) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun L : ℕ ↦ openASEPLKAdsorptionFormula L q α (Ωa / (L : ℝ)) (L - i L))
      Filter.atTop (nhds (Ωa * (1 - x))) := by
  have hq_pow : Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have ha := tendsto_const_div_natCast Ωa
  have hratio := tendsto_sub_div_self hx hLi
  have h1 :
      Filter.Tendsto (fun L : ℕ ↦ (Ωa / (L : ℝ)) * (((L - i L : ℕ) : ℝ) - 1))
        Filter.atTop (nhds (Ωa * (1 - x))) := by
    have h1' := (hratio.const_mul Ωa).sub ha
    rw [sub_zero] at h1'
    exact h1'.congr fun _ ↦ by ring
  have h2 :
      Filter.Tendsto (fun L : ℕ ↦ (Ωa / (L : ℝ)) * q ^ (L - i L)) Filter.atTop (nhds 0) := by
    have hmul := ha.mul (hq_pow.comp hLi); rwa [mul_zero] at hmul
  have h3 :
      Filter.Tendsto (fun L : ℕ ↦ (α - Ωa / (L : ℝ)) * q ^ (L - (L - i L)))
        Filter.atTop (nhds 0) := by
    have hqi : Filter.Tendsto (fun L : ℕ ↦ q ^ (L - (L - i L))) Filter.atTop (nhds 0) := by
      refine (hq_pow.comp hi).congr' ?_
      filter_upwards [hLi.eventually_ge_atTop 1] with L hLi1
      dsimp; rw [show L - (L - i L) = i L by omega]
    have hmul := ((tendsto_const_nhds (x := α)).sub ha).mul hqi; rwa [mul_zero] at hmul
  have h4 :
      Filter.Tendsto
        (fun L : ℕ ↦ (Ωa / (L : ℝ) - α - (Ωa / (L : ℝ)) * ((L - i L : ℕ) : ℝ)) * q ^ L)
        Filter.atTop (nhds 0) := by
    have hmul := ((ha.sub (tendsto_const_nhds (x := α))).sub (hratio.const_mul Ωa)).mul hq_pow
    rw [mul_zero] at hmul
    exact hmul.congr fun _ ↦ by ring
  have hden : Filter.Tendsto (fun L : ℕ ↦ 1 - q ^ L) Filter.atTop (nhds 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hq_pow; rwa [sub_zero] at hsub
  have htot := (((h1.add h2).add h3).add h4).div hden one_ne_zero
  rwa [add_zero, add_zero, add_zero, div_one] at htot

/-- Thermodynamic scaling limit of the bulk desorption rate
`openASEPLKDesorptionFormula L q (Ωb / L) β (L - i(L) + 1)` as $L \to \infty$ for $0 \le q < 1$
when $i(L) / L \to x$, $i(L) \to \infty$, and $L - i(L) \to \infty$. -/
theorem tendsto_openASEPLKDesorptionFormula_bulk {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (Ωb β x : ℝ) {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x))
    (hi : Filter.Tendsto i Filter.atTop Filter.atTop)
    (hLi : Filter.Tendsto (fun L : ℕ ↦ L - i L) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun L : ℕ ↦ openASEPLKDesorptionFormula L q (Ωb / (L : ℝ)) β (L - i L + 1))
      Filter.atTop (nhds (Ωb * (1 - x) + β)) := by
  have hq_pow : Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hb := tendsto_const_div_natCast Ωb
  have hratio := tendsto_sub_div_self hx hLi
  have h1 :
      Filter.Tendsto (fun L : ℕ ↦ (Ωb / (L : ℝ)) * (((L - i L + 1 : ℕ) : ℝ) - 1) + β)
        Filter.atTop (nhds (Ωb * (1 - x) + β)) :=
    ((hratio.const_mul Ωb).add (tendsto_const_nhds (x := β))).congr fun _ ↦ by push_cast; ring
  have h2 :
      Filter.Tendsto (fun L : ℕ ↦ (Ωb / (L : ℝ) - β) * q ^ (L - i L + 1))
        Filter.atTop (nhds 0) := by
    have hqLi := hq_pow.comp ((Filter.tendsto_add_atTop_nat 1).comp hLi)
    have hmul := (hb.sub (tendsto_const_nhds (x := β))).mul hqLi; rwa [mul_zero] at hmul
  have h3 :
      Filter.Tendsto (fun L : ℕ ↦ (Ωb / (L : ℝ)) * q ^ (L - (L - i L + 1)))
        Filter.atTop (nhds 0) := by
    have hqi : Filter.Tendsto (fun L : ℕ ↦ q ^ (L - (L - i L + 1))) Filter.atTop (nhds 0) := by
      have hi_pred : Filter.Tendsto (fun L : ℕ ↦ i L - 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.mpr fun b ↦ by
          filter_upwards [hi.eventually_ge_atTop (b + 1)] with L hL; omega
      refine (hq_pow.comp hi_pred).congr' ?_
      filter_upwards [hLi.eventually_ge_atTop 1] with L hLi1
      dsimp; rw [show L - (L - i L + 1) = i L - 1 by omega]
    have hmul := hb.mul hqi; rwa [mul_zero] at hmul
  have h4 :
      Filter.Tendsto
        (fun L : ℕ ↦ (Ωb / (L : ℝ) - (Ωb / (L : ℝ)) * ((L - i L + 1 : ℕ) : ℝ)) * q ^ L)
        Filter.atTop (nhds 0) := by
    have hmul := (hratio.const_mul Ωb).neg.mul hq_pow
    rw [mul_zero] at hmul
    exact hmul.congr fun _ ↦ by push_cast; ring
  have hden : Filter.Tendsto (fun L : ℕ ↦ 1 - q ^ L) Filter.atTop (nhds 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hq_pow; rwa [sub_zero] at hsub
  have htot := (((h1.add h2).sub h3).add h4).div hden one_ne_zero
  rwa [add_zero, sub_zero, add_zero, div_one] at htot

/-- Thermodynamic scaling limit of the full $q$-dependent open ASEP-LK consecutive sector-weight
ratio $(A_L - A_{L - i(L)}) / B_{L - i(L) + 1}$ for any $0 \le q < 1$ as $L \to \infty$ along
$i(L) / L \to x$, $i(L) \to \infty$, and $L - i(L) \to \infty$. -/
theorem tendsto_openASEPLK_stepRatio {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hden : Ωb * (1 - x) + β ≠ 0) {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x))
    (hi : Filter.Tendsto i Filter.atTop Filter.atTop)
    (hLi : Filter.Tendsto (fun L : ℕ ↦ L - i L) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun L : ℕ ↦
        (openASEPLKAdsorptionFormula L q α (Ωa / (L : ℝ)) L -
          openASEPLKAdsorptionFormula L q α (Ωa / (L : ℝ)) (L - i L)) /
          openASEPLKDesorptionFormula L q (Ωb / (L : ℝ)) β (L - i L + 1))
      Filter.atTop
      (nhds (openASEPLKAsymptoticRatio Ωa Ωb α β x)) := by
  have htop := tendsto_openASEPLKAdsorptionFormula_top hq0 hq1 Ωa α
  have hA := tendsto_openASEPLKAdsorptionFormula_bulk hq0 hq1 Ωa α x hx hi hLi
  have hB := tendsto_openASEPLKDesorptionFormula_bulk hq0 hq1 Ωb β x hx hi hLi
  have hnum :
      Filter.Tendsto
        (fun L : ℕ ↦
          openASEPLKAdsorptionFormula L q α (Ωa / (L : ℝ)) L -
            openASEPLKAdsorptionFormula L q α (Ωa / (L : ℝ)) (L - i L))
        Filter.atTop (nhds (Ωa * x + α)) := by
    have hsub := htop.sub hA
    have heq : (α + Ωa) - Ωa * (1 - x) = Ωa * x + α := by ring
    rwa [heq] at hsub
  exact hnum.div hB hden

/-- Thermodynamic scaling limit of the genuine sector-rate ratio
$(A_L - A_{L - i(L)}) / B_{L - i(L) + 1}$ in the closed ASEP stationary state
`closedASEPStationary L q` for any $0 \le q < 1$ as $L \to \infty$ along $i(L) / L \to x$,
$i(L) \to \infty$, and $L - i(L) \to \infty$. -/
theorem tendsto_openASEPLK_sectorRate_stepRatio {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hden : Ωb * (1 - x) + β ≠ 0) {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x))
    (hi : Filter.Tendsto i Filter.atTop Filter.atTop)
    (hLi : Filter.Tendsto (fun L : ℕ ↦ L - i L) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun L : ℕ ↦
        (sectorAdsorptionRate L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
          sectorAdsorptionRate L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (L - i L)) /
          sectorDesorptionRate L (closedASEPStationary L q)
            (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (L - i L + 1))
      Filter.atTop
      (nhds (openASEPLKAsymptoticRatio Ωa Ωb α β x)) := by
  refine (tendsto_openASEPLK_stepRatio hq0 hq1 hden hx hi hLi).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2, hi.eventually_ge_atTop 1,
    hLi.eventually_ge_atTop 1] with L hL hi1 hLi1
  have hqL : 1 - q ^ L ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hq0 hq1 (by omega : L ≠ 0)).ne'
  have hle1 : L - i L ≤ L := Nat.sub_le L (i L)
  have hle2 : L - i L + 1 ≤ L := by omega
  rw [openASEPLK_sectorAdsorptionRate hL le_rfl (qBinom_pos_of_nonneg hq0 le_rfl).ne' hqL,
    openASEPLK_sectorAdsorptionRate hL hle1 (qBinom_pos_of_nonneg hq0 hle1).ne' hqL,
    openASEPLK_sectorDesorptionRate hL hle2 (qBinom_pos_of_nonneg hq0 hle2).ne' hqL,
    ← openASEPLKAdsorptionFormula_def, ← openASEPLKAdsorptionFormula_def,
    ← openASEPLKDesorptionFormula_def]

/-- For $0 < \Omega_a + \Omega_b$ and $0 < \Omega_b (1 - x) + \beta$, the asymptotic open ASEP-LK
weight ratio is strictly less than $1$ if and only if $x$ lies to the left of the domain wall
$x_d$. -/
theorem openASEPLKAsymptoticRatio_lt_one_iff {Ωa Ωb α β x : ℝ}
    (hΩ : 0 < Ωa + Ωb) (hden : 0 < Ωb * (1 - x) + β) :
    openASEPLKAsymptoticRatio Ωa Ωb α β x < 1 ↔ x < domainWallPos Ωa Ωb α β := by
  rw [openASEPLKAsymptoticRatio_def, domainWallPos_def, div_lt_one hden, lt_div_iff₀ hΩ]
  constructor <;> intro h <;> linarith

/-- For $0 < \Omega_a + \Omega_b$ and $0 < \Omega_b (1 - x) + \beta$, the asymptotic open ASEP-LK
weight ratio equals $1$ if and only if $x$ coincides with the domain-wall position $x_d$. -/
theorem openASEPLKAsymptoticRatio_eq_one_iff {Ωa Ωb α β x : ℝ}
    (hΩ : 0 < Ωa + Ωb) (hden : 0 < Ωb * (1 - x) + β) :
    openASEPLKAsymptoticRatio Ωa Ωb α β x = 1 ↔ x = domainWallPos Ωa Ωb α β := by
  rw [openASEPLKAsymptoticRatio_def, domainWallPos_def, div_eq_one_iff_eq hden.ne',
    eq_div_iff hΩ.ne']
  constructor <;> intro h <;> linarith

/-- For $0 < \Omega_a + \Omega_b$ and $0 < \Omega_b (1 - x) + \beta$, the asymptotic open ASEP-LK
weight ratio is strictly greater than $1$ if and only if $x$ lies to the right of the domain wall
$x_d$. -/
theorem one_lt_openASEPLKAsymptoticRatio_iff {Ωa Ωb α β x : ℝ}
    (hΩ : 0 < Ωa + Ωb) (hden : 0 < Ωb * (1 - x) + β) :
    1 < openASEPLKAsymptoticRatio Ωa Ωb α β x ↔ domainWallPos Ωa Ωb α β < x := by
  rw [openASEPLKAsymptoticRatio_def, domainWallPos_def, one_lt_div hden, div_lt_iff₀ hΩ]
  constructor <;> intro h <;> linarith

/-- Low-density phase boundary of the open ASEP-LK ($0 < \Omega_a + \Omega_b$): the domain-wall
position satisfies $x_d > 1$ if and only if $\alpha + \Omega_a < \beta$. -/
theorem one_lt_domainWallPos_iff {Ωa Ωb α β : ℝ} (hΩ : 0 < Ωa + Ωb) :
    1 < domainWallPos Ωa Ωb α β ↔ α + Ωa < β := by
  rw [domainWallPos_def, one_lt_div hΩ]
  constructor <;> intro h <;> linarith

/-- Domain-wall (shock) phase region of the open ASEP-LK ($0 < \Omega_a + \Omega_b$): the
domain-wall position lies strictly inside the open chain ($0 < x_d < 1$) if and only if
$\alpha - \Omega_b < \beta < \alpha + \Omega_a$. -/
theorem domainWallPos_mem_Ioo_iff {Ωa Ωb α β : ℝ} (hΩ : 0 < Ωa + Ωb) :
    (0 < domainWallPos Ωa Ωb α β ∧ domainWallPos Ωa Ωb α β < 1) ↔
      (α - Ωb < β ∧ β < α + Ωa) := by
  rw [domainWallPos_def, div_pos_iff_of_pos_right hΩ, div_lt_one hΩ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- High-density phase boundary of the open ASEP-LK ($0 < \Omega_a + \Omega_b$): the domain-wall
position satisfies $x_d < 0$ if and only if $\beta < \alpha - \Omega_b$. -/
theorem domainWallPos_lt_zero_iff {Ωa Ωb α β : ℝ} (hΩ : 0 < Ωa + Ωb) :
    domainWallPos Ωa Ωb α β < 0 ↔ β < α - Ωb := by
  rw [domainWallPos_def, div_lt_iff₀ hΩ, zero_mul]
  constructor <;> intro h <;> linarith

end

end Papers.arxiv_2406_02675
