module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nascimento, R. Sanchis, D. Ungaretti,
   "Percolation with random one-dimensional reinforcements", arXiv:2406.08614,
   https://arxiv.org/abs/2406.08614, DOI: https://doi.org/10.1016/j.spa.2025.104704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2406_08614.Defs
public import Papers.arxiv_2406_08614.StackSymmetry
import PaperLib.Combinatorics.GraphMinor.PlanarAccessReduce
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.QuasiTransitiveSharpness
import PaperLib.Probability.Percolation.SubcriticalDecay
import Mathlib.Analysis.SpecialFunctions.Log.Summable
/-!
# Stack Model Cones, Quenched Disconnection, and Logarithmic Ball Growth (`arxiv-2406.08614`)
Upwards and downwards stack cones, quenched cone disconnection bounds, logarithmic ball growth, and
finite-reinforced-region cluster reductions for Section 4.
## Main declarations
- **Upwards and downwards stack cones**: `stackUpCone`,
  `stackDownCone`, `stackUpCone_eq_iUnion_layer`, `stackDownCone_eq_iUnion_layer`,
  `stackDownCone_mono_of_le`, `disjoint_stackUpCone_stackDownCone`,
  `not_adj_stackUpCone_stackDownCone`, `stackUpperRegion_subset_stackUpCone`,
  `stackLowerRegion_subset_stackDownCone`, `verticalReflectIso_image_stackDownCone`,
  `verticalReflectIso_image_stackUpCone`.
- **Cone crossing & quenched disconnection**:
  `bondMeasure_real_stackCone_conn_le`, `stackBoxEdgeCount`,
  `inhomBondMeasure_real_stackCone_disconn_ge`, `inhomBondMeasure_real_stackRegion_disconn_ge`,
  `exists_stack_disconn_ge_of_summable`, `not_bondMeasure_real_stackCone_conn_le_paper`.
- **Logarithmic ball growth & inverse**: `stackPhi`, `stackPhiInv`,
  `ncard_metricBall_strictMono`, `le_stackPhiInv_iff`, `ncard_realMetricBall_stackPhiInv_le`,
  `exists_stackPhi_of_integrable_log_ball`.
- **Cluster reduction**: `inhomBondTheta_eq_zero_of_ae_finite_reinforced`.
## Source correspondence
- `main.tex`: `\label{def:stackcones}` (`stackUpCone`,
  `stackDownCone`); `\label{prop:coneinequality}` (`bondMeasure_real_stackCone_conn_le`,
  `exists_stack_disconn_ge_of_summable`, `inhomBondMeasure_real_stackCone_disconn_ge`,
  `inhomBondMeasure_real_stackRegion_disconn_ge`); `\label{prop:stackhyp}` (`stackPhi`,
  `stackPhiInv`, `exists_stackPhi_of_integrable_log_ball`).
## Formalization notes
- Lines 712–725: $|B_G(n)|$ is integer-valued and takes discrete jumps,
  so a literal inverse satisfying $|B_G(\varphi^{-1}(y))| = e^{\alpha y}$ need not exist; defining
  the generalized inverse $\psi(y) = \sup \{m \in \mathbb{N} \mid \varphi(m) \le y\}$ gives exact
  equivalence $m \le \psi(y) \iff \varphi(m) \le y$ and $|B_G(\psi(y))| \le e^{\alpha y}$.
## Formalization Notes
- Lines 695–700: for `Λ ∈ A_k`, the display asserts
  `ℙ_p(W_k^+ ↔ W_k^-) ≤ e^{-2 c l₀} (∑_{n ≥ 1} |B_G(φ^{-1}(n + L))| e^{-cn})^2`.
  Because the `n = 0` cone layers sit at vertical height `Z(k) ± l₀` (minimum vertical separation
  `2 l₀`), re-indexing by `m = n + 1 ≥ 1` introduces a factor `e^{2c}`, yielding the sharp
  prefactor `e^{-2c(l₀ - 1)}` (`bondMeasure_real_stackCone_conn_le`); the unshifted `e^{-2 c l₀}`
  bound fails at `l₀ = 1` on `hasse ℤ` (`not_bondMeasure_real_stackCone_conn_le_paper`).
-/
@[expose] public section
namespace Papers.arxiv_2406_08614
open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped ENNReal Topology
/-! ### 3. Definition 3 & Proposition 2: Stack Cones and Quenched Disconnection -/
section StackCones
variable {V : Type*} (G : SimpleGraph V) (o : V)
/-- Upwards cone `W_k^+ = ⋃_{n ≥ 0} B_G(ψ(n + L + 1)) × [Z(k) + l₀ + n, ∞)`. -/
def stackUpCone (ψ : ℝ → ℝ) (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k : ℤ) : Set (V × ℤ) :=
  ⋃ n : ℕ, realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1)) ×ˢ
    {z : ℤ | stackCenter Λ k + (l₀ : ℤ) + (n : ℤ) ≤ z}
theorem stackUpCone_def (ψ : ℝ → ℝ) (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k : ℤ) :
    stackUpCone G o ψ L l₀ Λ k =
      ⋃ n : ℕ, realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1)) ×ˢ
        {z : ℤ | stackCenter Λ k + (l₀ : ℤ) + (n : ℤ) ≤ z} := rfl
@[simp, grind =] theorem mem_stackUpCone {ψ : ℝ → ℝ} {L l₀ : ℕ} {Λ : ℤ → ℕ+} {k : ℤ}
    {u : V × ℤ} :
    u ∈ stackUpCone G o ψ L l₀ Λ k ↔
      ∃ n : ℕ, u.1 ∈ realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1)) ∧
        stackCenter Λ k + (l₀ : ℤ) + (n : ℤ) ≤ u.2 := by simp [stackUpCone]
/-- Downwards cone `W_k^- = ⋃_{n ≥ 0} B_G(ψ(n + L + 1)) × (-∞, Z(k) - l₀ - n]`. -/
def stackDownCone (ψ : ℝ → ℝ) (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k : ℤ) : Set (V × ℤ) :=
  ⋃ n : ℕ, realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1)) ×ˢ
    {z : ℤ | z ≤ stackCenter Λ k - (l₀ : ℤ) - (n : ℤ)}
theorem stackDownCone_def (ψ : ℝ → ℝ) (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k : ℤ) :
    stackDownCone G o ψ L l₀ Λ k =
      ⋃ n : ℕ, realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1)) ×ˢ
        {z : ℤ | z ≤ stackCenter Λ k - (l₀ : ℤ) - (n : ℤ)} := rfl
@[simp, grind =] theorem mem_stackDownCone {ψ : ℝ → ℝ} {L l₀ : ℕ} {Λ : ℤ → ℕ+} {k : ℤ}
    {u : V × ℤ} :
    u ∈ stackDownCone G o ψ L l₀ Λ k ↔
      ∃ n : ℕ, u.1 ∈ realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1)) ∧
        u.2 ≤ stackCenter Λ k - (l₀ : ℤ) - (n : ℤ) := by simp [stackDownCone]
/-- Vertical reflection maps `stackDownCone G o ψ L l₀ Λ k` onto
`stackUpCone G o ψ L l₀ (stackEnvReflect Λ) (-k)`. -/
@[simp] theorem verticalReflectIso_image_stackDownCone (ψ : ℝ → ℝ) (L l₀ : ℕ)
    (Λ : ℤ → ℕ+) (k : ℤ) :
    verticalReflectIso G '' stackDownCone G o ψ L l₀ Λ k =
      stackUpCone G o ψ L l₀ (stackEnvReflect Λ) (-k) := by
  ext ⟨v, z⟩
  simp only [Set.mem_image, Prod.exists, verticalReflectIso_apply, Prod.mk.injEq,
    mem_stackDownCone, mem_stackUpCone, stackCenter_stackEnvReflect, neg_neg]
  constructor
  · rintro ⟨w, m, ⟨n, hw, hm⟩, rfl, rfl⟩
    exact ⟨n, hw, by omega⟩
  · rintro ⟨n, hv, hz⟩
    exact ⟨v, -z, ⟨n, hv, by omega⟩, rfl, neg_neg z⟩
/-- Vertical reflection maps `stackUpCone G o ψ L l₀ Λ k` onto
`stackDownCone G o ψ L l₀ (stackEnvReflect Λ) (-k)`. -/
@[simp] theorem verticalReflectIso_image_stackUpCone (ψ : ℝ → ℝ) (L l₀ : ℕ)
    (Λ : ℤ → ℕ+) (k : ℤ) :
    verticalReflectIso G '' stackUpCone G o ψ L l₀ Λ k =
      stackDownCone G o ψ L l₀ (stackEnvReflect Λ) (-k) := by
  have h := verticalReflectIso_image_stackDownCone G o ψ L l₀ (stackEnvReflect Λ) (-k)
  rw [stackEnvReflect_involutive, neg_neg] at h
  have himg := congrArg (fun S ↦ verticalReflectIso G '' S) h.symm
  rwa [← Set.image_comp, show (verticalReflectIso G ∘ verticalReflectIso G) = id from
    funext fun ⟨v, z⟩ ↦ Prod.ext rfl (neg_neg z), Set.image_id] at himg
/-- Exact layer decomposition of `stackUpCone` when `ψ` is monotone. -/
theorem stackUpCone_eq_iUnion_layer {ψ : ℝ → ℝ} (hψ : Monotone ψ) (L l₀ : ℕ)
    (Λ : ℤ → ℕ+) (k : ℤ) :
    stackUpCone G o ψ L l₀ Λ k =
      ⋃ n : ℕ, realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1)) ×ˢ
        ({stackCenter Λ k + (l₀ : ℤ) + (n : ℤ)} : Set ℤ) := by
  ext ⟨v, z⟩
  simp only [mem_stackUpCone, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hv, hz⟩; obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hz)
    refine ⟨n + d, realMetricBall_mono G (hψ ?_) hv, by omega⟩
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
  · rintro ⟨n, hv, rfl⟩; exact ⟨n, hv, le_rfl⟩
/-- Exact layer decomposition of `stackDownCone` when `ψ` is monotone. -/
theorem stackDownCone_eq_iUnion_layer {ψ : ℝ → ℝ} (hψ : Monotone ψ) (L l₀ : ℕ)
    (Λ : ℤ → ℕ+) (k : ℤ) :
    stackDownCone G o ψ L l₀ Λ k =
      ⋃ n : ℕ, realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1)) ×ˢ
        ({stackCenter Λ k - (l₀ : ℤ) - (n : ℤ)} : Set ℤ) := by
  ext ⟨v, z⟩
  simp only [mem_stackDownCone, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hv, hz⟩; obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hz)
    refine ⟨n + d, realMetricBall_mono G (hψ ?_) hv, by omega⟩
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
  · rintro ⟨n, hv, rfl⟩; exact ⟨n, hv, le_rfl⟩
/-- When `hψ` is monotone, `stackDownCone` is monotone in `k`: `k₁ ≤ k₂ → W_{k₁}^- ⊆ W_{k₂}^-`. -/
theorem stackDownCone_mono_of_le {ψ : ℝ → ℝ} (hψ : Monotone ψ) (L l₀ : ℕ)
    (Λ : ℤ → ℕ+) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    stackDownCone G o ψ L l₀ Λ k₁ ⊆ stackDownCone G o ψ L l₀ Λ k₂ := by
  rintro ⟨v, z⟩ hu; rw [mem_stackDownCone] at hu ⊢; rcases hu with ⟨n, hv, hz⟩
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le
    ((mul_nonneg (by norm_num) (sub_nonneg.mpr hk)).trans (stackCenter_sub_ge Λ hk))
  refine ⟨n + d, realMetricBall_mono G (hψ ?_) hv, by dsimp only at hz ⊢; omega⟩
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
/-- When `1 ≤ l₀`, `stackUpCone` and `stackDownCone` are disjoint. -/
theorem disjoint_stackUpCone_stackDownCone (ψ : ℝ → ℝ) (L : ℕ) {l₀ : ℕ} (hl₀ : 1 ≤ l₀)
    (Λ : ℤ → ℕ+) (k : ℤ) :
    Disjoint (stackUpCone G o ψ L l₀ Λ k) (stackDownCone G o ψ L l₀ Λ k) := by
  rw [Set.disjoint_left]; rintro ⟨v, z⟩ hu hw
  rw [mem_stackUpCone] at hu; rw [mem_stackDownCone] at hw
  rcases hu with ⟨n₁, _, hz₁⟩; rcases hw with ⟨n₂, _, hz₂⟩; dsimp only at hz₁ hz₂; omega
/-- When `1 ≤ l₀`, no edge of `G □ hasse ℤ` joins `stackUpCone` to `stackDownCone`. -/
theorem not_adj_stackUpCone_stackDownCone (ψ : ℝ → ℝ) (L : ℕ) {l₀ : ℕ} (hl₀ : 1 ≤ l₀)
    (Λ : ℤ → ℕ+) (k : ℤ) :
    ∀ u ∈ stackUpCone G o ψ L l₀ Λ k, ∀ w ∈ stackDownCone G o ψ L l₀ Λ k,
      ¬ (G □ hasse ℤ).Adj u w := by
  rintro ⟨v₁, z₁⟩ hu ⟨v₂, z₂⟩ hw hadj
  rw [mem_stackUpCone] at hu; rw [mem_stackDownCone] at hw
  rcases hu with ⟨n₁, _, hz₁⟩; rcases hw with ⟨n₂, _, hz₂⟩
  rw [boxProd_adj, adj_hasse_int_iff] at hadj; dsimp only at hz₁ hz₂; omega
/-- On `stackGoodEvent ψ L l₀ k`, `R_k^+ ⊆ W_k^+` for all `k ∈ ℤ`. -/
theorem stackUpperRegion_subset_stackUpCone {ψ : ℝ → ℝ} {L l₀ : ℕ} {Λ : ℤ → ℕ+} {k : ℤ}
    (hΛ : Λ ∈ stackGoodEvent ψ L l₀ k) :
    stackUpperRegion G o Λ k ⊆ stackUpCone G o ψ L l₀ Λ k := by
  rintro ⟨v, z⟩ hu; rw [mem_stackUpperRegion] at hu; obtain ⟨m, hkm, hm⟩ := hu
  rw [mem_stackBox] at hm; obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - k by omega)
  have hj1 : 1 ≤ j := by omega
  have hm_eq : m = k + (j : ℤ) := by omega
  subst hm_eq
  have hrad := (hΛ.2.2 j hj1).1; have hgap := stackCenter_sub_ge_of_lt Λ hkm
  have hl₀_le : (l₀ : ℤ) ≤ (Λ k : ℤ) := by exact_mod_cast hΛ.1
  rw [mem_stackUpCone]; refine ⟨j - 1, ?_, by dsimp only; omega⟩
  have hv' : v ∈ realMetricBall G o (Λ (k + (j : ℤ)) : ℝ) := by
    rw [show (Λ (k + (j : ℤ)) : ℝ) = ((Λ (k + (j : ℤ)) : ℕ) : ℝ) by norm_cast,
      realMetricBall_natCast]
    exact hm.1
  refine realMetricBall_mono G ?_ hv'
  rwa [show ((j - 1 : ℕ) : ℝ) + (L : ℝ) + 1 = (j : ℝ) + (L : ℝ) by
    rw [Nat.cast_sub hj1]; ring]
/-- On `stackGoodEvent ψ L l₀ k`, `R_k^- ⊆ W_k^-` for all `k ∈ ℤ`. -/
theorem stackLowerRegion_subset_stackDownCone {ψ : ℝ → ℝ} {L l₀ : ℕ} {Λ : ℤ → ℕ+} {k : ℤ}
    (hΛ : Λ ∈ stackGoodEvent ψ L l₀ k) :
    stackLowerRegion G o Λ k ⊆ stackDownCone G o ψ L l₀ Λ k := by
  have hrefl : stackEnvReflect Λ ∈ stackGoodEvent ψ L l₀ (-k) :=
    (stackEnvReflect_mem_stackGoodEvent_iff ψ L l₀ k (stackEnvReflect Λ)).mp (by simpa using hΛ)
  intro u hu
  have himg : verticalReflectIso G u ∈ stackUpperRegion G o (stackEnvReflect Λ) (-k) := by
    rw [← verticalReflectIso_image_stackLowerRegion]; exact ⟨u, hu, rfl⟩
  have hback : verticalReflectIso G (verticalReflectIso G u) ∈
      verticalReflectIso G '' stackUpCone G o ψ L l₀ (stackEnvReflect Λ) (-k) :=
    ⟨verticalReflectIso G u, stackUpperRegion_subset_stackUpCone G o hrefl himg, rfl⟩
  rw [verticalReflectIso_image_stackUpCone, stackEnvReflect_involutive, neg_neg] at hback
  rcases u with ⟨v, z⟩; simpa using hback
private lemma measureReal_iUnion_countable_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : ι → Set Ω)
    (hf : Summable (fun i : ι ↦ P.real (f i))) :
    P.real (⋃ i : ι, f i) ≤ ∑' i : ι, P.real (f i) := by
  have h1 : P (⋃ i : ι, f i) ≤ ∑' i : ι, P (f i) := measure_iUnion_le f
  have h_eq : ∀ i : ι, P (f i) = ENNReal.ofReal (P.real (f i)) := fun i ↦
    (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  simp_rw [h_eq] at h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hf] at h1
  rw [measureReal_def]
  exact (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr h1 |>.trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg))
/-- **Homogeneous Cone-Crossing Upper Bound**: under subcritical
two-point exponential decay with rate `c > 0`, if `ψ` is monotone and
`∑_{n ≥ 1} |B_G(ψ(n + L))| e^{-cn} < ∞`, then for every `Λ` and `k ∈ ℤ`,
`ℙ_p(W_k^+ ↔ W_k^-) ≤ e^{-2c(l₀ - 1)} (∑_{m ≥ 1} |B_G(ψ(m + L))| e^{-cm})^2`. -/
theorem bondMeasure_real_stackCone_conn_le [G.LocallyFinite] (hconn : G.Connected)
    {p : unitInterval} {c : ℝ} (hc : 0 < c)
    (hdecay : ∀ x y : V × ℤ,
      (G □ hasse ℤ).bondTwoPoint p x y ≤ Real.exp (-c * ((G □ hasse ℤ).dist x y : ℝ)))
    {ψ : ℝ → ℝ} (hψ : Monotone ψ) {L : ℕ}
    (hsum : Summable (fun m : ℕ ↦
      ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
        Real.exp (-c * ((m + 1 : ℕ) : ℝ))))
    {l₀ : ℕ} (hl₀ : 1 ≤ l₀) (Λ : ℤ → ℕ+) (k : ℤ) :
    ((G □ hasse ℤ).bondMeasure p).real
        {ω | ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ≤
      Real.exp (-2 * c * ((l₀ : ℝ) - 1)) *
        (∑' m : ℕ, ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
          Real.exp (-c * ((m + 1 : ℕ) : ℝ))) ^ 2 := by
  classical
  have _ : Countable V := hconn.countable_of_locallyFinite
  have hconn_prod : (G □ hasse ℤ).Connected := hconn.boxProd connected_hasse_int
  let B_layer : ℕ → Finset V := fun n ↦
    (finite_realMetricBall G o (ψ ((n : ℝ) + (L : ℝ) + 1))).toFinset
  let zUp : ℕ → ℤ := fun n ↦ stackCenter Λ k + (l₀ : ℤ) + (n : ℤ)
  let zDown : ℕ → ℤ := fun m ↦ stackCenter Λ k - (l₀ : ℤ) - (m : ℤ)
  let pairEv : ℕ × ℕ → Set ((G □ hasse ℤ).edgeSet → Bool) := fun nm ↦
    ⋃ u ∈ B_layer nm.1, ⋃ w ∈ B_layer nm.2,
      (G □ hasse ℤ).bondConnEvent (u, zUp nm.1) (w, zDown nm.2)
  have hcov : {ω | ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
      ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ⊆ ⋃ nm : ℕ × ℕ, pairEv nm := by
    intro ω ⟨u, hu, w, hw, hr⟩
    rw [stackUpCone_eq_iUnion_layer G o hψ] at hu
    rw [stackDownCone_eq_iUnion_layer G o hψ] at hw
    rcases Set.mem_iUnion.mp hu with ⟨n, hu_n⟩
    rcases Set.mem_iUnion.mp hw with ⟨m, hw_m⟩
    rcases u with ⟨u₁, u₂⟩; rcases w with ⟨w₁, w₂⟩
    rcases hu_n with ⟨hu₁, rfl⟩; rcases hw_m with ⟨hw₁, rfl⟩
    refine Set.mem_iUnion.mpr ⟨(n, m), Set.mem_biUnion
      ((finite_realMetricBall G o _).mem_toFinset.mpr hu₁)
      (Set.mem_biUnion ((finite_realMetricBall G o _).mem_toFinset.mpr hw₁) hr)⟩
  let a : ℕ → ℝ := fun n ↦
    ((realMetricBall G o (ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
      Real.exp (-c * ((n + 1 : ℕ) : ℝ))
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun _ ↦ by positivity
  have ha_sum : Summable a := hsum
  have hpair_le : ∀ nm : ℕ × ℕ,
      ((G □ hasse ℤ).bondMeasure p).real (pairEv nm) ≤
        Real.exp (-2 * c * ((l₀ : ℝ) - 1)) * (a nm.1 * a nm.2) := fun ⟨n, m⟩ ↦ by
    have hfin1 := measureReal_biUnion_finset_le (μ := (G □ hasse ℤ).bondMeasure p) (B_layer n)
      fun u ↦ ⋃ w ∈ B_layer m, (G □ hasse ℤ).bondConnEvent (u, zUp n) (w, zDown m)
    refine hfin1.trans ?_
    have hpt : ∀ u ∈ B_layer n, ∀ w ∈ B_layer m,
        ((G □ hasse ℤ).bondMeasure p).real
          ((G □ hasse ℤ).bondConnEvent (u, zUp n) (w, zDown m)) ≤
          Real.exp (-c * (2 * (l₀ : ℝ) + (n : ℝ) + (m : ℝ))) := fun u _ w _ ↦ by
      rw [← bondTwoPoint_def]
      refine (hdecay (u, zUp n) (w, zDown m)).trans (Real.exp_le_exp.mpr ?_)
      have hdist_ge : 2 * l₀ + n + m ≤ (G □ hasse ℤ).dist (u, zUp n) (w, zDown m) := by
        have hed := verticalProd_edist_ge_vertical_dist G u w (zUp n) (zDown m)
        rw [← (hconn_prod (u, zUp n) (w, zDown m)).coe_dist_eq_edist, Nat.cast_le] at hed
        have habs : (zUp n - zDown m).natAbs = 2 * l₀ + n + m := by dsimp [zUp, zDown]; omega
        omega
      have hdist_r : 2 * (l₀ : ℝ) + (n : ℝ) + (m : ℝ) ≤
          ((G □ hasse ℤ).dist (u, zUp n) (w, zDown m) : ℝ) := by exact_mod_cast hdist_ge
      nlinarith
    have hcard : ∀ r : ℕ, ((B_layer r).card : ℝ) =
        ((realMetricBall G o (ψ (((r + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) := fun r ↦ by
      have heq_arg : (r : ℝ) + (L : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) + (L : ℝ) := by push_cast; ring
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, heq_arg]
    calc ∑ u ∈ B_layer n, ((G □ hasse ℤ).bondMeasure p).real
            (⋃ w ∈ B_layer m, (G □ hasse ℤ).bondConnEvent (u, zUp n) (w, zDown m))
        ≤ ∑ u ∈ B_layer n, ∑ w ∈ B_layer m,
            ((G □ hasse ℤ).bondMeasure p).real
              ((G □ hasse ℤ).bondConnEvent (u, zUp n) (w, zDown m)) :=
          Finset.sum_le_sum fun u _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _u ∈ B_layer n, ∑ _w ∈ B_layer m,
            Real.exp (-c * (2 * (l₀ : ℝ) + (n : ℝ) + (m : ℝ))) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun w hw ↦ hpt u hu w hw
      _ = ((B_layer n).card : ℝ) * ((B_layer m).card : ℝ) *
            Real.exp (-c * (2 * (l₀ : ℝ) + (n : ℝ) + (m : ℝ))) := by
          simp [Finset.sum_const, mul_assoc]
      _ = Real.exp (-2 * c * ((l₀ : ℝ) - 1)) * (a n * a m) := by
          rw [hcard n, hcard m]
          dsimp only [a]
          have hexp : Real.exp (-c * (2 * (l₀ : ℝ) + (n : ℝ) + (m : ℝ))) =
              Real.exp (-2 * c * ((l₀ : ℝ) - 1)) *
                Real.exp (-c * ((n + 1 : ℕ) : ℝ)) *
                Real.exp (-c * ((m + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
  have ha_norm : Summable (fun n : ℕ ↦ ‖a n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (ha_nn _)] using ha_sum
  have haa_sum : Summable (fun nm : ℕ × ℕ ↦ a nm.1 * a nm.2) :=
    (ha_norm.mul_of_nonneg ha_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun nm ↦ mul_nonneg (ha_nn nm.1) (ha_nn nm.2))
      (fun nm ↦ by simp [Real.norm_eq_abs, abs_of_nonneg (ha_nn _)])
  have hsum_pair : Summable (fun nm : ℕ × ℕ ↦
      Real.exp (-2 * c * ((l₀ : ℝ) - 1)) * (a nm.1 * a nm.2)) := haa_sum.mul_left _
  have hsum_ev : Summable (fun nm : ℕ × ℕ ↦ ((G □ hasse ℤ).bondMeasure p).real (pairEv nm)) :=
    hsum_pair.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hpair_le
  calc ((G □ hasse ℤ).bondMeasure p).real
          {ω | ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
            ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w}
      ≤ ((G □ hasse ℤ).bondMeasure p).real (⋃ nm : ℕ × ℕ, pairEv nm) := measureReal_mono hcov
    _ ≤ ∑' nm : ℕ × ℕ, ((G □ hasse ℤ).bondMeasure p).real (pairEv nm) :=
        measureReal_iUnion_countable_le _ pairEv hsum_ev
    _ ≤ ∑' nm : ℕ × ℕ, Real.exp (-2 * c * ((l₀ : ℝ) - 1)) * (a nm.1 * a nm.2) :=
        Summable.tsum_le_tsum hpair_le hsum_ev hsum_pair
    _ = Real.exp (-2 * c * ((l₀ : ℝ) - 1)) * (∑' m : ℕ, a m) ^ 2 := by
        rw [tsum_mul_left, ← ha_sum.tsum_mul_tsum ha_sum haa_sum, sq]
/-- Edge count `c(G, l₀)` of all edges in `G □ hasse ℤ` incident to `box G o 0 (2 * l₀)`. -/
noncomputable def stackBoxEdgeCount (l₀ : ℕ) : ℕ :=
  {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G o 0 (2 * (l₀ : ℝ))}.ncard
theorem stackBoxEdgeCount_def (l₀ : ℕ) :
    stackBoxEdgeCount G o l₀ =
      {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G o 0 (2 * (l₀ : ℝ))}.ncard := rfl
theorem stackBoxEdgeCount_pos [G.LocallyFinite] (l₀ : ℕ) : 1 ≤ stackBoxEdgeCount G o l₀ := by
  rw [stackBoxEdgeCount_def]
  have hfin : {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G o 0 (2 * (l₀ : ℝ))}.Finite :=
    finite_incidentEdges_box G o 0 (2 * (l₀ : ℝ))
  have hadj : (G □ hasse ℤ).Adj (o, 0) (o, 1) :=
    boxProd_adj_right.mpr (adj_hasse_int_iff.mpr (.inl rfl))
  have hmem : s((o, 0), (o, 1)) ∈
      {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G o 0 (2 * (l₀ : ℝ))} := by
    refine ⟨(G □ hasse ℤ).mem_edgeSet.mpr hadj, (o, 0), Sym2.mem_mk_left _ _, ?_⟩
    rw [mem_box]
    refine ⟨self_mem_realMetricBall G o (by positivity), ?_, ?_⟩ <;>
      · dsimp only; push_cast; linarith [Nat.cast_nonneg (α := ℝ) l₀]
  exact (Set.ncard_pos hfin).mpr ⟨_, hmem⟩
private lemma ncard_incidentEdges_stackBox_le [G.LocallyFinite] {l₀ : ℕ} {Λ : ℤ → ℕ+} {k : ℤ}
    (hle : (Λ k : ℕ) ≤ 2 * l₀) :
    ({e : (G □ hasse ℤ).edgeSet | ∃ x ∈ e.1, x ∈ stackBox G o Λ k}).ncard ≤
      stackBoxEdgeCount G o l₀ := by
  let a := stackCenter Λ k
  let E_sub : Set (G □ hasse ℤ).edgeSet :=
    {e : (G □ hasse ℤ).edgeSet | ∃ x ∈ e.1, x ∈ stackBox G o Λ k}
  let E_big : Set (Sym2 (V × ℤ)) :=
    {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G o a (2 * (l₀ : ℝ))}
  let E_zero : Set (Sym2 (V × ℤ)) :=
    {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G o 0 (2 * (l₀ : ℝ))}
  have hfin_big : E_big.Finite := finite_incidentEdges_box G o a (2 * (l₀ : ℝ))
  have hbox_sub : stackBox G o Λ k ⊆ box G o a (2 * (l₀ : ℝ)) := by
    rw [stackBox_def]; refine box_mono G ?_
    have h' : ((Λ k : ℕ) : ℝ) ≤ 2 * (l₀ : ℝ) := by exact_mod_cast hle
    simpa using h'
  have h1 : E_sub.ncard ≤ E_big.ncard := by
    rw [← Set.ncard_image_of_injective E_sub Subtype.val_injective]
    refine Set.ncard_le_ncard (fun e he ↦ ?_) hfin_big
    rcases he with ⟨⟨e_val, he_mem⟩, ⟨x, hx, hxk⟩, rfl⟩
    exact ⟨he_mem, x, hx, hbox_sub hxk⟩
  let φ := verticalShiftIso G a
  have himg : Sym2.map φ '' E_zero = E_big := by
    ext e; simp only [Set.mem_image, E_zero, E_big, Set.mem_sep_iff]
    constructor
    · rintro ⟨e₀, ⟨he₀, u, hue₀, hubox⟩, rfl⟩
      induction e₀ using Sym2.ind with | _ x y =>
      have hadj : (G □ hasse ℤ).Adj (φ x) (φ y) :=
        φ.map_rel_iff.mpr ((G □ hasse ℤ).mem_edgeSet.mp he₀)
      refine ⟨(G □ hasse ℤ).mem_edgeSet.mpr hadj, φ u, ?_, ?_⟩
      · rcases Sym2.mem_iff.mp hue₀ with rfl | rfl <;> simp
      · have hsh := verticalShiftIso_image_box G a o 0 (2 * (l₀ : ℝ))
        rw [zero_add] at hsh; rw [← hsh]; exact ⟨u, hubox, rfl⟩
    · rintro ⟨he, u, hue, hubox⟩
      induction e using Sym2.ind with | _ x y =>
      refine ⟨s(φ.symm x, φ.symm y), ⟨?_, φ.symm u, ?_, ?_⟩, ?_⟩
      · exact (G □ hasse ℤ).mem_edgeSet.mpr
          (φ.symm.map_rel_iff.mpr ((G □ hasse ℤ).mem_edgeSet.mp he))
      · rcases Sym2.mem_iff.mp hue with rfl | rfl <;> simp
      · have hsh := verticalShiftIso_image_box G (-a) o a (2 * (l₀ : ℝ))
        rw [add_neg_cancel] at hsh; rw [← hsh, ← verticalShiftIso_symm]
        exact ⟨u, hubox, rfl⟩
      · simp
  have h2 : E_big.ncard = E_zero.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]
  exact h1.trans_eq (h2.trans rfl)
/-- **Quenched Cone Disconnection Lower Bound** (`\label{prop:coneinequality}`, cone form):
whenever `1 ≤ l₀`, `Λ ∈ stackGoodEvent ψ L l₀ k`, and the homogeneous `p`-connection probability
between `W_k^+` and `W_k^-` is at most `1 / 2`, we have for all `p, q ∈ [0, 1]`:
`ℙ_{p,q}^{R(Λ)}(W_k^+ ↮ W_k^-) ≥ (1 / 2) * (1 - q) ^ c(G, l₀)`. -/
theorem inhomBondMeasure_real_stackCone_disconn_ge [G.LocallyFinite] (hconn : G.Connected)
    {ψ : ℝ → ℝ} {L l₀ : ℕ} (hl₀ : 1 ≤ l₀) {Λ : ℤ → ℕ+} {k : ℤ}
    (hΛ : Λ ∈ stackGoodEvent ψ L l₀ k) {p q : unitInterval}
    (hconn_le : ((G □ hasse ℤ).bondMeasure p).real
      {ω | ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
        ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ≤ 1 / 2) :
    (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ ≤
      (inhomBondMeasure (G □ hasse ℤ) (stackRegion G o Λ) p q).real
        {ω | ¬ ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  let R := stackRegion G o Λ
  let U := stackUpCone G o ψ L l₀ Λ k
  let W := stackDownCone G o ψ L l₀ Λ k
  let Ev : Set ((G □ hasse ℤ).edgeSet → Bool) :=
    {ω | ∃ u ∈ U, ∃ w ∈ W, ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w}
  let D : Set ((G □ hasse ℤ).edgeSet → Bool) := Evᶜ
  have hmEv : MeasurableSet Ev := by
    rw [show Ev = ⋃ (u : V × ℤ) (_ : u ∈ U) (w : V × ℤ) (_ : w ∈ W),
        (G □ hasse ℤ).bondConnEvent u w by ext ω; simp [Ev, bondConnEvent_def]]
    exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun w ↦
      MeasurableSet.iUnion fun _ ↦ (G □ hasse ℤ).measurableSet_bondConnEvent u w
  have hmD : MeasurableSet D := hmEv.compl
  have hD_ge : (1 / 2 : ℝ) ≤ ((G □ hasse ℤ).bondMeasure p).real D := by
    have hc : ((G □ hasse ℤ).bondMeasure p).real D + ((G □ hasse ℤ).bondMeasure p).real Dᶜ = 1 :=
      probReal_add_probReal_compl hmD
    have hDc : Dᶜ = Ev := compl_compl Ev
    rw [hDc] at hc; change ((G □ hasse ℤ).bondMeasure p).real Ev ≤ 1 / 2 at hconn_le; linarith
  by_cases hpq : p ≤ q
  · let B := stackBox G o Λ k
    have hR : R ⊆ B ∪ U ∪ W := by
      intro x hx
      change x ∈ stackRegion G o Λ at hx
      rw [stackRegion_eq_union G o Λ k] at hx
      rcases hx with (hxU | hxB) | hxW
      · exact Or.inl (Or.inr (stackUpperRegion_subset_stackUpCone G o hΛ hxU))
      · exact Or.inl (Or.inl hxB)
      · exact Or.inr (stackLowerRegion_subset_stackDownCone G o hΛ hxW)
    have hlift := inhomBondMeasure_real_disconn_inter_closed_ge (G □ hasse ℤ) hR
      (disjoint_stackUpCone_stackDownCone G o ψ L hl₀ Λ k)
      (not_adj_stackUpCone_stackDownCone G o ψ L hl₀ Λ k) p q
    let E_B : Set (G □ hasse ℤ).edgeSet := {e | ∃ x ∈ e.1, x ∈ B}
    have hEB_fin : E_B.Finite := by
      have h1 : (Subtype.val '' E_B).Finite := by
        refine (finite_incidentEdges_box G o (stackCenter Λ k) (Λ k : ℝ)).subset ?_
        rintro _ ⟨⟨e_val, he⟩, hx, rfl⟩; exact ⟨he, hx⟩
      exact h1.of_finite_image Subtype.val_injective.injOn
    have hF_ge : (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ ≤
        (inhomBondMeasure (G □ hasse ℤ) R p q).real {ω | ∀ e ∈ E_B, ω e = false} := by
      have hcard_le : E_B.ncard ≤ stackBoxEdgeCount G o l₀ :=
        ncard_incidentEdges_stackBox_le G o hΛ.2.1
      exact (pow_le_pow_of_le_one (sub_nonneg.mpr q.2.2) (sub_le_self 1 q.2.1) hcard_le).trans
        (inhomBondMeasure_real_closed_set_ge_of_le (G □ hasse ℤ) R hpq hEB_fin)
    calc (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀
        = (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ * (1 / 2 : ℝ) := mul_comm _ _
      _ ≤ (inhomBondMeasure (G □ hasse ℤ) R p q).real {ω | ∀ e ∈ E_B, ω e = false} *
            ((G □ hasse ℤ).bondMeasure p).real D :=
          mul_le_mul hF_ge hD_ge (by norm_num) measureReal_nonneg
      _ ≤ (inhomBondMeasure (G □ hasse ℤ) R p q).real (D ∩ {ω | ∀ e ∈ E_B, ω e = false}) := hlift
      _ ≤ (inhomBondMeasure (G □ hasse ℤ) R p q).real D := measureReal_mono Set.inter_subset_left
  · have hqp : q ≤ p := le_of_not_ge hpq
    have hupEv : IsUpperSet Ev := fun ω₁ ω₂ hle ⟨u, hu, w, hw, ⟨walk⟩⟩ ↦
      ⟨u, hu, w, hw, ⟨walk.mapLe ((G □ hasse ℤ).bondOpenGraph_mono hle)⟩⟩
    have hprof : inhomBondProfile (G □ hasse ℤ) R p q ≤ fun _ ↦ p := fun e ↦ by
      by_cases he : edgeInRegion R e
      · rw [inhomBondProfile_of_mem _ he]; exact hqp
      · rw [inhomBondProfile_of_notMem _ he]
    have hmono := bernoulliProdMeasure_real_mono_of_isUpperSet hprof hupEv hmEv
    rw [← inhomBondMeasure_def, ← bernoulliHomMeasure_def, ← SimpleGraph.bondMeasure_def] at hmono
    have hc1 := probReal_compl_eq_one_sub (μ := inhomBondMeasure (G □ hasse ℤ) R p q) hmEv
    have hc2 := probReal_compl_eq_one_sub (μ := (G □ hasse ℤ).bondMeasure p) hmEv
    have hD_mono : ((G □ hasse ℤ).bondMeasure p).real D ≤
        (inhomBondMeasure (G □ hasse ℤ) R p q).real D := by
      change ((G □ hasse ℤ).bondMeasure p).real Evᶜ ≤
        (inhomBondMeasure (G □ hasse ℤ) R p q).real Evᶜ
      linarith
    have hpow_le : (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr q.2.2) (sub_le_self 1 q.2.1)
    calc (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀
        ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ = 1 / 2 := mul_one _
      _ ≤ ((G □ hasse ℤ).bondMeasure p).real D := hD_ge
      _ ≤ (inhomBondMeasure (G □ hasse ℤ) R p q).real D := hD_mono
/-- **Quenched Region Disconnection Lower Bound**:
since `R_k^+ ⊆ W_k^+` and `R_k^- ⊆ W_k^-` on `A_k`, disconnecting `W_k^+` from `W_k^-` implies
disconnecting `R_k^+` from `R_k^-`. -/
theorem inhomBondMeasure_real_stackRegion_disconn_ge [G.LocallyFinite] (hconn : G.Connected)
    {ψ : ℝ → ℝ} {L l₀ : ℕ} (hl₀ : 1 ≤ l₀) {Λ : ℤ → ℕ+} {k : ℤ}
    (hΛ : Λ ∈ stackGoodEvent ψ L l₀ k) {p q : unitInterval}
    (hconn_le : ((G □ hasse ℤ).bondMeasure p).real
      {ω | ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
        ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ≤ 1 / 2) :
    (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ ≤
      (inhomBondMeasure (G □ hasse ℤ) (stackRegion G o Λ) p q).real
        {ω | ¬ ∃ u ∈ stackUpperRegion G o Λ k, ∃ w ∈ stackLowerRegion G o Λ k,
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := by
  refine (inhomBondMeasure_real_stackCone_disconn_ge G o hconn hl₀ hΛ hconn_le).trans
    (measureReal_mono fun ω hω ⟨u, hu, w, hw, hr⟩ ↦
      hω ⟨u, stackUpperRegion_subset_stackUpCone G o hΛ hu,
          w, stackLowerRegion_subset_stackDownCone G o hΛ hw, hr⟩)
/-- **Proposition 2**: for `p ∈ [0, 1]` with two-point
exponential decay rate `c > 0`, monotone `ψ`, and summable `∑_{m ≥ 1} |B_G(ψ(m + L))| e^{-cm}`,
there exists `M₀ ≥ 1` such that for all `l₀ ≥ M₀`, `q ∈ [0, 1)`, `k ∈ ℤ`, and
`Λ ∈ stackGoodEvent ψ L l₀ k`, both `ℙ_{p,q}^{R(Λ)}(W_k^+ ↮ W_k^-)` and
`ℙ_{p,q}^{R(Λ)}(R_k^+ ↮ R_k^-)` are bounded below by `(1 / 2) * (1 - q) ^ c(G, l₀) > 0`. -/
theorem exists_stack_disconn_ge_of_summable [G.LocallyFinite] (hconn : G.Connected)
    {p : unitInterval} {c : ℝ} (hc : 0 < c)
    (hdecay : ∀ x y : V × ℤ,
      (G □ hasse ℤ).bondTwoPoint p x y ≤ Real.exp (-c * ((G □ hasse ℤ).dist x y : ℝ)))
    {ψ : ℝ → ℝ} (hψ : Monotone ψ) {L : ℕ}
    (hsum : Summable (fun m : ℕ ↦
      ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
        Real.exp (-c * ((m + 1 : ℕ) : ℝ)))) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ ⦃l₀ : ℕ⦄, M₀ ≤ l₀ → ∀ ⦃q : unitInterval⦄, (q : ℝ) < 1 →
      ∀ (k : ℤ) ⦃Λ : ℤ → ℕ+⦄, Λ ∈ stackGoodEvent ψ L l₀ k →
        0 < (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ ∧
        (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ ≤
          (inhomBondMeasure (G □ hasse ℤ) (stackRegion G o Λ) p q).real
            {ω | ¬ ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
              ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ∧
        (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ ≤
          (inhomBondMeasure (G □ hasse ℤ) (stackRegion G o Λ) p q).real
            {ω | ¬ ∃ u ∈ stackUpperRegion G o Λ k, ∃ w ∈ stackLowerRegion G o Λ k,
              ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  set S : ℝ := ∑' m : ℕ,
    ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
      Real.exp (-c * ((m + 1 : ℕ) : ℝ))
  have htend0 :
      Tendsto (fun l₀ : ℕ ↦ Real.exp (-2 * c * ((l₀ : ℝ) - 1)) * S ^ 2) atTop (nhds 0) := by
    have hlin : Tendsto (fun l₀ : ℕ ↦ -2 * c * ((l₀ : ℝ) - 1)) atTop atBot := by
      have h1 : Tendsto (fun l₀ : ℕ ↦ (l₀ : ℝ) - 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact Tendsto.const_mul_atTop_of_neg (by linarith) h1
    have hexp0 : Tendsto (fun l₀ : ℕ ↦ Real.exp (-2 * c * ((l₀ : ℝ) - 1))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa only [zero_mul] using hexp0.mul_const (S ^ 2)
  obtain ⟨M₁, hM₁⟩ := (tendsto_order.mp htend0).2 (1 / 2) (by norm_num) |> eventually_atTop.mp
  refine ⟨max 1 M₁, le_max_left 1 M₁, fun l₀ hl₀ q hq k Λ hΛ ↦ ?_⟩
  have hl₀1 : 1 ≤ l₀ := (le_max_left 1 M₁).trans hl₀
  have hl₀M : M₁ ≤ l₀ := (le_max_right 1 M₁).trans hl₀
  have hconn_le : ((G □ hasse ℤ).bondMeasure p).real
      {ω | ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
        ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ≤ 1 / 2 :=
    (bondMeasure_real_stackCone_conn_le G o hconn hc hdecay hψ hsum hl₀1 Λ k).trans
      (hM₁ l₀ hl₀M).le
  have hcone_q := inhomBondMeasure_real_stackCone_disconn_ge G o hconn hl₀1 hΛ (q := q) hconn_le
  have hpos : 0 < (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀ :=
    mul_pos (by norm_num) (pow_pos (sub_pos.mpr hq) _)
  refine ⟨hpos, hcone_q, hcone_q.trans (measureReal_mono fun ω hω ⟨u, hu, w, hw, hr⟩ ↦
    hω ⟨u, stackUpperRegion_subset_stackUpCone G o hΛ hu,
        w, stackLowerRegion_subset_stackDownCone G o hΛ hw, hr⟩)⟩
/-- Counterexample to the unshifted prefactor `e^{-2 c l₀}` in `\label{connection}`
(`main.tex` lines 695–700): on `G = hasse ℤ`, `o = 0`, `μ = Geom(1/2)`, `p = 1 / 1000`,
`c = Real.log 200`, `φ(x) = ψ(x) = max x 0`, `L = 1`, `l₀ = 1`, `k = 1`, `Λ ≡ 1 ∈ A_1`,
all standing and Proposition 2 hypotheses hold, yet `ℙ_p(W_1^+ ↔ W_1^-) ≥ 10^{-6}` whereas
`e^{-2c} (∑_{n ≥ 1} |B_ℤ(n + 1)| e^{-cn})^2 < 2.5 × 10^{-7}`. -/
theorem not_bondMeasure_real_stackCone_conn_le_paper :
    ¬ ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite] [Infinite V] (_ : G.Connected)
      (_ : G.IsQuasiTransitive) (o : V) (μ : Measure ℕ+) [IsProbabilityMeasure μ]
      {p : unitInterval} (_ : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0))
      {c : ℝ} (_ : 0 < c)
      (_ : ∀ x y : V × ℤ,
        (G □ hasse ℤ).bondTwoPoint p x y ≤ Real.exp (-c * ((G □ hasse ℤ).dist x y : ℝ)))
      {φ ψ : ℝ → ℝ} (_ : Monotone φ) (_ : ∀ r, 0 ≤ φ r) (_ : Tendsto φ atTop atTop)
      (_ : Integrable (fun k : ℕ+ ↦ φ (k : ℝ)) μ) (_ : Monotone ψ)
      (_ : ∀ (m : ℕ) {y : ℝ}, 0 ≤ y → ((m : ℝ) ≤ ψ y ↔ φ (m : ℝ) ≤ y))
      {L l₀ : ℕ} (_ : L = stackMinCutoff μ φ) (_ : 1 ≤ l₀)
      (_ : 0 < μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀})
      (_ : Summable (fun m : ℕ ↦
        ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
          Real.exp (-c * ((m + 1 : ℕ) : ℝ))))
      (k : ℤ) (_ : 1 ≤ k) (Λ : ℤ → ℕ+), Λ ∈ stackGoodEvent ψ L l₀ k →
      ((G □ hasse ℤ).bondMeasure p).real
          {ω | ∃ u ∈ stackUpCone G o ψ L l₀ Λ k, ∃ w ∈ stackDownCone G o ψ L l₀ Λ k,
            ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ≤
        Real.exp (-2 * c * (l₀ : ℝ)) *
          (∑' m : ℕ, ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
            Real.exp (-c * ((m + 1 : ℕ) : ℝ))) ^ 2 := by
  intro hall
  let pt : ℕ → ℕ+ := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
  let μ : Measure ℕ+ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]; simp_rw [pow_succ']
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  let p : unitInterval := ⟨1 / 1000, by norm_num, by norm_num⟩
  let c : ℝ := Real.log 200
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hdeg : ∀ x : ℤ × ℤ, (hasse ℤ □ hasse ℤ).degree x ≤ 4 := fun x ↦ by
    let S : Finset (ℤ × ℤ) := {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}
    have hsub : (hasse ℤ □ hasse ℤ).neighborFinset x ⊆ S := by
      intro y hy
      rw [mem_neighborFinset, boxProd_adj, adj_hasse_int_iff, adj_hasse_int_iff] at hy
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rcases hy with ⟨h1 | h1, h2⟩ | ⟨h2 | h2, h1⟩ <;> omega
    have hScard : S.card ≤ 4 := by
      dsimp only [S]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    rw [← (hasse ℤ □ hasse ℤ).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans hScard
  have hpc_ge : (1 : ℝ) / 3 ≤ (hasse ℤ □ hasse ℤ).bondCritProb (0, 0) := by
    have h := SimpleGraph.one_div_sub_one_le_bondCritProb_of_locallyFinite
      (hasse ℤ □ hasse ℤ) hdeg (by norm_num : 2 ≤ 4) (0, 0)
    norm_num at h; exact h
  have hp_lt : (p : ℝ) < (hasse ℤ □ hasse ℤ).bondCritProb (0, 0) :=
    lt_of_lt_of_le (by norm_num [p]) hpc_ge
  have hconn_prod : (hasse ℤ □ hasse ℤ).Connected :=
    connected_hasse_int.boxProd connected_hasse_int
  have hdecay : ∀ x y : ℤ × ℤ, (hasse ℤ □ hasse ℤ).bondTwoPoint p x y ≤
      Real.exp (-c * ((hasse ℤ □ hasse ℤ).dist x y : ℝ)) := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp only [dist_self, Nat.cast_zero, mul_zero, Real.exp_zero]
      rw [bondTwoPoint_def]; exact measureReal_le_one
    · have hb := (hasse ℤ □ hasse ℤ).bondTwoPoint_le_exp_decay_of_locallyFinite hdeg
        (by norm_num : 2 ≤ 4) p (hconn_prod x y) hxy
      have hd_pos : 1 ≤ (hasse ℤ □ hasse ℤ).dist x y := by
        by_contra! hd0
        have hzero : (hasse ℤ □ hasse ℤ).dist x y = 0 := Nat.lt_one_iff.mp hd0
        exact hxy (((hconn_prod x y).dist_eq_zero_iff).mp hzero)
      obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
        (hasse ℤ □ hasse ℤ).dist x y ≠ 0)
      have hrate : (4 : ℝ) / ((4 : ℝ) - 1) * (((4 : ℝ) - 1) * (p : ℝ)) ^ (d + 1) ≤
          (1 / 200 : ℝ) ^ (d + 1) := by
        have h35 : (3 / 5 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hdecomp : ((4 : ℝ) - 1) * (p : ℝ) = (3 / 5 : ℝ) * (1 / 200 : ℝ) := by norm_num [p]
        rw [hdecomp, mul_pow, pow_succ (3 / 5 : ℝ) d]
        have hle1 : (4 : ℝ) / ((4 : ℝ) - 1) * ((3 / 5 : ℝ) ^ d * (3 / 5 : ℝ)) ≤ 1 := by nlinarith
        have hpow_nn : 0 ≤ (1 / 200 : ℝ) ^ (d + 1) := by positivity
        calc (4 : ℝ) / ((4 : ℝ) - 1) * ((3 / 5 : ℝ) ^ d * (3 / 5 : ℝ) * (1 / 200 : ℝ) ^ (d + 1))
            = ((4 : ℝ) / ((4 : ℝ) - 1) * ((3 / 5 : ℝ) ^ d * (3 / 5 : ℝ))) *
                (1 / 200 : ℝ) ^ (d + 1) := by ring
          _ ≤ 1 * (1 / 200 : ℝ) ^ (d + 1) := mul_le_mul_of_nonneg_right hle1 hpow_nn
          _ = (1 / 200 : ℝ) ^ (d + 1) := one_mul _
      have hexp : (1 / 200 : ℝ) ^ ((hasse ℤ □ hasse ℤ).dist x y) =
          Real.exp (-c * ((hasse ℤ □ hasse ℤ).dist x y : ℝ)) := by
        have h200 : (1 / 200 : ℝ) = Real.exp (-c) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
        rw [h200, ← Real.exp_nat_mul]; ring_nf
      rw [hd_eq] at hb
      exact hb.trans (hrate.trans_eq (hd_eq ▸ hexp))
  let φ : ℝ → ℝ := fun r ↦ max r 0
  let ψ : ℝ → ℝ := fun y ↦ max y 0
  have hφ_mono : Monotone φ := fun _ _ h ↦ max_le_max_right 0 h
  have hφ_nn : ∀ r : ℝ, 0 ≤ φ r := fun r ↦ le_max_right r 0
  have hφ_tend : Tendsto φ atTop atTop := tendsto_atTop_mono (fun r ↦ le_max_left r 0) tendsto_id
  have hφ_int : Integrable (fun k : ℕ+ ↦ φ (k : ℝ)) μ := by
    refine ⟨(Measurable.of_discrete).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    have hterm : ∀ n : ℕ, ∫⁻ k : ℕ+, ‖φ (k : ℝ)‖ₑ
        ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) =
        ((n + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul, mul_comm]
      have hφ_eq : φ ((pt n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        max_eq_left (Nat.cast_nonneg _)
      rw [hφ_eq, Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hterm]
    have hreal_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
      have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
        (hs.mul_right (1 / 2 : ℝ)).congr fun n ↦ by rw [pow_succ']; ring
      have h2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
        summable_geometric_two.comp_injective Nat.succ_injective
      exact (h1.add h2).congr fun n ↦ by push_cast; ring
    have hne := hreal_sum.tsum_ofReal_ne_top
    rw [lt_top_iff_ne_top]; convert hne using 1; refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity)]
    norm_cast; simp
  have hψ_mono : Monotone ψ := fun _ _ h ↦ max_le_max_right 0 h
  have hφψ : ∀ (m : ℕ) {y : ℝ}, 0 ≤ y → ((m : ℝ) ≤ ψ y ↔ φ (m : ℝ) ≤ y) := fun m y hy ↦ by
    dsimp only [φ, ψ]; rw [max_eq_left hy, max_eq_left (Nat.cast_nonneg _)]
  have hpt0_pos : 0 < μ {pt 0} := by
    rw [Measure.sum_apply _ (MeasurableSet.singleton (pt 0))]
    have h0 : ((2 : ℝ≥0∞)⁻¹ ^ 1) • Measure.dirac (pt 0) {pt 0} ≤
        ∑' n : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) {pt 0} :=
      le_tsum (fun n : ℕ ↦ (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) {pt 0}) 0
    have hpos0 : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹ ^ 1) • Measure.dirac (pt 0) {pt 0} := by
      simp [smul_eq_mul]
    exact hpos0.trans_le h0
  have h1_pos : 0 < μ.real {1} := by
    have hpt0_1 : pt 0 = 1 := rfl
    rw [← hpt0_1, measureReal_def]
    exact ENNReal.toReal_pos hpt0_pos.ne' (measure_ne_top μ _)
  have hL_eq : stackMinCutoff μ φ = 1 := by
    rw [stackMinCutoff_def]
    refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨1, ?_⟩ fun l hl ↦ ?_)
    · refine h1_pos.trans_le (measureReal_mono fun k hk ↦ ?_)
      rw [Set.mem_singleton_iff.mp hk]; simp [φ]
    · refine h1_pos.trans_le (measureReal_mono fun k hk ↦ ?_)
      rw [Set.mem_singleton_iff.mp hk]; simp [φ]
    · by_contra! hl0
      have hl_zero : l = 0 := Nat.lt_one_iff.mp hl0
      subst hl_zero
      have hemp : {k : ℕ+ | φ (k : ℝ) ≤ ((0 : ℕ) : ℝ)} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
        exact lt_of_lt_of_le (by norm_num) (hk1.trans (le_max_left _ _))
      change 0 < μ.real {k : ℕ+ | φ (k : ℝ) ≤ ((0 : ℕ) : ℝ)} at hl
      rw [hemp, measureReal_empty] at hl; exact lt_irrefl 0 hl
  have hl₀_pos : 0 < μ.real {m : ℕ+ | 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * 1} :=
    h1_pos.trans_le (measureReal_mono fun k hk ↦ by rw [Set.mem_singleton_iff.mp hk]; simp)
  have hball_le : ∀ n : ℕ, ((hasse ℤ).metricBall 0 n).ncard ≤ 2 * n + 1 := fun n ↦ by
    have hsub : (hasse ℤ).metricBall 0 n ⊆ (Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) := by
      intro z hz; rw [mem_metricBall_iff, ← (connected_hasse_int 0 z).coe_dist_eq_edist,
        dist_hasse_int, Nat.cast_le] at hz
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    calc ((hasse ℤ).metricBall 0 n).ncard
        ≤ ((Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc (-(n : ℤ)) (n : ℤ)).card := Set.ncard_coe_finset _
      _ = 2 * n + 1 := by simp [Int.card_Icc]; omega
  let L : ℕ := stackMinCutoff μ φ
  let term : ℕ → ℝ := fun m ↦
    ((realMetricBall (hasse ℤ) 0 (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
      Real.exp (-c * ((m + 1 : ℕ) : ℝ))
  have hterm_le : ∀ m : ℕ, term m ≤ (1 / 40 : ℝ) * (1 / 100 : ℝ) ^ m := fun m ↦ by
    have hpsi : ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)) = ((m + 2 : ℕ) : ℝ) := by
      dsimp only [L]; rw [hL_eq]; dsimp only [ψ]; rw [max_eq_left (by positivity)]; push_cast; ring
    have hcard_le : ((realMetricBall (hasse ℤ) 0 (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) ≤
        5 * (2 : ℝ) ^ m := by
      rw [hpsi, realMetricBall_natCast]
      have h1 : (((hasse ℤ).metricBall 0 (m + 2)).ncard : ℝ) ≤ 2 * (m : ℝ) + 5 := by
        exact_mod_cast (hball_le (m + 2)).trans (by omega)
      have h2 : 2 * (m : ℝ) + 5 ≤ 5 * (2 : ℝ) ^ m := by
        clear h1 hpsi
        induction m with
        | zero => norm_num
        | succ k ih =>
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          rw [pow_succ]; push_cast; linarith
      exact h1.trans h2
    have hexp_eq : Real.exp (-c * ((m + 1 : ℕ) : ℝ)) = (1 / 200 : ℝ) ^ (m + 1) := by
      have h200 : Real.exp (-c) = (1 / 200 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [← h200, ← Real.exp_nat_mul]; ring_nf
    calc term m
        ≤ (5 * (2 : ℝ) ^ m) * (1 / 200 : ℝ) ^ (m + 1) := by
          dsimp only [term]; rw [hexp_eq]
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (1 / 40 : ℝ) * (1 / 100 : ℝ) ^ m := by
          rw [pow_succ (1 / 200 : ℝ) m]; ring_nf
          rw [← mul_pow]; ring_nf
  have hgeom_sum : Summable (fun m : ℕ ↦ (1 / 40 : ℝ) * (1 / 100 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 40)
  have hsum : Summable term :=
    hgeom_sum.of_nonneg_of_le (fun _ ↦ by dsimp [term]; positivity) hterm_le
  let Λ : ℤ → ℕ+ := fun _ ↦ 1
  have hΛ : Λ ∈ stackGoodEvent ψ L 1 1 := by
    refine ⟨le_rfl, by simp [Λ], fun j hj ↦ ⟨?_, ?_⟩⟩ <;>
      · dsimp only [Λ, ψ]; simp only [PNat.val_ofNat, Nat.cast_one]
        rw [max_eq_left (by positivity)]
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith [Nat.cast_nonneg (α := ℝ) L]
  have h_ineq := hall (hasse ℤ) connected_hasse_int isQuasiTransitive_hasse_int 0 μ hp_lt hc
    hdecay hφ_mono hφ_nn hφ_tend hφ_int hψ_mono hφψ rfl le_rfl hl₀_pos hsum 1 le_rfl Λ hΛ
  have hS_le : (∑' m : ℕ, term m) ≤ 1 / 10 := by
    calc (∑' m : ℕ, term m)
        ≤ ∑' m : ℕ, (1 / 40 : ℝ) * (1 / 100 : ℝ) ^ m := hsum.tsum_le_tsum hterm_le hgeom_sum
      _ = (1 / 40 : ℝ) * ∑' m : ℕ, (1 / 100 : ℝ) ^ m := tsum_mul_left
      _ = (1 / 40 : ℝ) * (1 - 1 / 100 : ℝ)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ 1 / 10 := by norm_num
  have hS_nn : 0 ≤ ∑' m : ℕ, term m := tsum_nonneg fun _ ↦ by dsimp [term]; positivity
  have hRHS_lt : Real.exp (-2 * c * ((1 : ℕ) : ℝ)) * (∑' m : ℕ, term m) ^ 2 ≤ 1 / 4000000 := by
    have hexp2 : Real.exp (-2 * c * ((1 : ℕ) : ℝ)) = 1 / 40000 := by
      have h200 : Real.exp (-c) = (1 / 200 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      calc Real.exp (-2 * c * ((1 : ℕ) : ℝ))
          = (Real.exp (-c)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
        _ = (1 / 200 : ℝ) ^ 2 := by rw [h200]
        _ = 1 / 40000 := by norm_num
    rw [hexp2]
    nlinarith [pow_le_pow_left₀ hS_nn hS_le 2]
  have hZ1 : stackCenter Λ 1 = 2 := by
    rw [stackCenter_pos Λ (by decide : (0 : ℤ) < 1)]; simp [Λ]
  have hu3 : ((0 : ℤ), (3 : ℤ)) ∈ stackUpCone (hasse ℤ) 0 ψ L 1 Λ 1 :=
    (mem_stackUpCone (hasse ℤ) 0).mpr
      ⟨0, self_mem_realMetricBall (hasse ℤ) 0 (by dsimp [ψ]; positivity), by rw [hZ1]; omega⟩
  have hw1 : ((0 : ℤ), (1 : ℤ)) ∈ stackDownCone (hasse ℤ) 0 ψ L 1 Λ 1 :=
    (mem_stackDownCone (hasse ℤ) 0).mpr
      ⟨0, self_mem_realMetricBall (hasse ℤ) 0 (by dsimp [ψ]; positivity), by rw [hZ1]; omega⟩
  have hadj32 : (hasse ℤ □ hasse ℤ).Adj ((0 : ℤ), (3 : ℤ)) ((0 : ℤ), (2 : ℤ)) :=
    boxProd_adj_right.mpr (adj_hasse_int_iff.mpr (.inr rfl))
  have hadj21 : (hasse ℤ □ hasse ℤ).Adj ((0 : ℤ), (2 : ℤ)) ((0 : ℤ), (1 : ℤ)) :=
    boxProd_adj_right.mpr (adj_hasse_int_iff.mpr (.inr rfl))
  let w_path : (hasse ℤ □ hasse ℤ).Walk ((0 : ℤ), (3 : ℤ)) ((0 : ℤ), (1 : ℤ)) :=
    Walk.cons hadj32 (Walk.cons hadj21 .nil)
  have hw_isPath : w_path.IsPath := ⟨⟨by simp [w_path]⟩, by simp [w_path]⟩
  have hsub_path : (hasse ℤ □ hasse ℤ).pathOpenEvent w_path ⊆
      {ω | ∃ u ∈ stackUpCone (hasse ℤ) 0 ψ L 1 Λ 1,
        ∃ w ∈ stackDownCone (hasse ℤ) 0 ψ L 1 Λ 1,
        ((hasse ℤ □ hasse ℤ).bondOpenGraph ω).Reachable u w} := by
    intro ω hω
    obtain ⟨_, h1⟩ := (mem_pathOpenEvent.mp hω) s((0, 3), (0, 2)) (by simp [w_path])
    obtain ⟨_, h2⟩ := (mem_pathOpenEvent.mp hω) s((0, 2), (0, 1)) (by simp [w_path])
    exact ⟨(0, 3), hu3, (0, 1), hw1,
      ⟨Walk.cons ⟨hadj32, h1⟩ (Walk.cons ⟨hadj21, h2⟩ .nil)⟩⟩
  have hLHS_ge : (1 : ℝ) / 1000000 ≤
      ((hasse ℤ □ hasse ℤ).bondMeasure p).real
        {ω | ∃ u ∈ stackUpCone (hasse ℤ) 0 ψ L 1 Λ 1,
          ∃ w ∈ stackDownCone (hasse ℤ) 0 ψ L 1 Λ 1,
          ((hasse ℤ □ hasse ℤ).bondOpenGraph ω).Reachable u w} := by
    have hpath_eq := (hasse ℤ □ hasse ℤ).bondMeasure_real_pathOpenEvent p hw_isPath
    have hlen : w_path.length = 2 := rfl
    rw [hlen] at hpath_eq
    have hp2 : (1 : ℝ) / 1000000 = (p : ℝ) ^ 2 := by norm_num [p]
    rw [hp2, ← hpath_eq]
    exact measureReal_mono hsub_path
  have hcontra := hLHS_ge.trans (h_ineq.trans hRHS_lt)
  norm_num at hcontra
end StackCones
/-! ### 4. Proposition 3: Logarithmic Ball Growth -/
section StackPhi
variable {V : Type*} (G : SimpleGraph V) (o : V)
/-- Strictly increasing ball cardinality on an infinite connected locally finite graph:
`(G.metricBall o n).ncard < (G.metricBall o (n + 1)).ncard` for every `n : ℕ`. -/
theorem ncard_metricBall_strictMono [G.LocallyFinite] [Infinite V] (hconn : G.Connected) :
    StrictMono (fun n : ℕ ↦ (G.metricBall o n).ncard) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hne : (G.metricBall o n)ᶜ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    exact Set.infinite_univ (hemp ▸ G.finite_metricBall o n)
  obtain ⟨z, hz⟩ := hne
  have hgt : n < G.dist o z := by
    by_contra! hle
    exact hz (mem_metricBall_iff.mpr ((hconn o z).coe_dist_eq_edist ▸ Nat.cast_le.mpr hle))
  obtain ⟨walk, hlen⟩ := (hconn o z).exists_walk_length_eq_dist
  let y := walk.getVert (n + 1)
  have hy_edist : G.edist o y ≤ ((n + 1 : ℕ) : ℕ∞) := by
    have htake := (walk.take (n + 1)).edist_le
    rw [Walk.take_length, min_eq_left (by omega : n + 1 ≤ walk.length)] at htake
    simpa [y] using htake
  have hy_not_n : y ∉ G.metricBall o n := fun hmem ↦ by
    have hed_yz : G.edist y z ≤ ((walk.length - (n + 1) : ℕ) : ℕ∞) := by
      have hdrop := (walk.drop (n + 1)).edist_le
      rw [Walk.drop_length] at hdrop
      simpa [y, show min (n + 1) walk.length = n + 1 by omega] using hdrop
    have htri : G.edist o z ≤ G.edist o y + G.edist y z := G.edist_triangle
    rw [← (hconn o z).coe_dist_eq_edist, ← hlen] at htri
    have hsum : G.edist o y + G.edist y z ≤ ((n + (walk.length - (n + 1)) : ℕ) : ℕ∞) := by
      push_cast; exact add_le_add (mem_metricBall_iff.mp hmem) hed_yz
    have hle_len := Nat.cast_le.mp (htri.trans hsum)
    omega
  exact Set.ncard_lt_ncard ⟨G.metricBall_mono (Nat.le_succ n), fun hsub ↦
    hy_not_n (hsub (mem_metricBall_iff.mpr hy_edist))⟩ (G.finite_metricBall o (n + 1))
/-- Rescaled logarithmic ball growth `φ(r) = (2 / c) * log |B_G(r)|` for `r ≥ 0`. -/
noncomputable def stackPhi (c r : ℝ) : ℝ :=
  if 0 ≤ r then (2 / c) * Real.log ((realMetricBall G o r).ncard : ℝ) else 0
theorem stackPhi_def (c r : ℝ) :
    stackPhi G o c r =
      if 0 ≤ r then (2 / c) * Real.log ((realMetricBall G o r).ncard : ℝ) else 0 := rfl
@[simp] theorem stackPhi_natCast (c : ℝ) (n : ℕ) :
    stackPhi G o c (n : ℝ) = (2 / c) * Real.log ((G.metricBall o n).ncard : ℝ) := by
  rw [stackPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.cast_nonneg n) h,
    realMetricBall_natCast]
@[simp] theorem stackPhi_zero (c : ℝ) : stackPhi G o c 0 = 0 := by
  simpa using stackPhi_natCast G o c 0
theorem stackPhi_nonneg [G.LocallyFinite] {c : ℝ} (hc : 0 < c) (r : ℝ) :
    0 ≤ stackPhi G o c r := by
  rw [stackPhi_def]; split_ifs with hr
  · have h1 : (1 : ℝ) ≤ ((realMetricBall G o r).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (finite_realMetricBall G o r)).mpr
        ⟨o, self_mem_realMetricBall G o hr⟩
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  · exact le_rfl
theorem stackPhi_mono [G.LocallyFinite] {c : ℝ} (hc : 0 < c) : Monotone (stackPhi G o c) := by
  intro r₁ r₂ hr
  by_cases hr₁ : 0 ≤ r₁
  · have hr₂ : 0 ≤ r₂ := hr₁.trans hr
    rw [stackPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hr₁ h,
      stackPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hr₂ h]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by positivity)
    · exact_mod_cast (Set.ncard_pos (finite_realMetricBall G o r₁)).mpr
        ⟨o, self_mem_realMetricBall G o hr₁⟩
    · exact_mod_cast Set.ncard_le_ncard (realMetricBall_mono G hr) (finite_realMetricBall G o r₂)
  · rw [stackPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr₁]; exact stackPhi_nonneg G o hc r₂
/-- Generalized inverse `ψ(y) = sSup {m : ℕ | stackPhi G o c m ≤ y}` for `y ≥ 0` (`0` for `y < 0`),
giving exact discrete inversion without assuming surjectivity of `|B_G(n)|`. -/
noncomputable def stackPhiInv (c y : ℝ) : ℝ :=
  if 0 ≤ y then ((sSup {m : ℕ | stackPhi G o c (m : ℝ) ≤ y} : ℕ) : ℝ) else 0
theorem stackPhiInv_def (c y : ℝ) :
    stackPhiInv G o c y =
      if 0 ≤ y then ((sSup {m : ℕ | stackPhi G o c (m : ℝ) ≤ y} : ℕ) : ℝ) else 0 := rfl
private lemma bddAbove_stackPhi_sublevel [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    {c : ℝ} (hc : 0 < c) (y : ℝ) :
    BddAbove {m : ℕ | stackPhi G o c (m : ℝ) ≤ y} := by
  have hstrict := ncard_metricBall_strictMono G o hconn
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((c / 2) * max y 0))
  refine ⟨N, fun m hm ↦ ?_⟩
  change stackPhi G o c (m : ℝ) ≤ y at hm
  by_contra! hgt
  have hm_ge : N + 1 ≤ (G.metricBall o m).ncard :=
    (Nat.succ_le_of_lt hgt).trans (hstrict.id_le m)
  have hlog : (c / 2) * max y 0 < Real.log ((G.metricBall o m).ncard : ℝ) := by
    have hcard_gt : Real.exp ((c / 2) * max y 0) < ((G.metricBall o m).ncard : ℝ) :=
      hN.trans_le (by exact_mod_cast (Nat.le_succ N).trans hm_ge)
    rwa [Real.lt_log_iff_exp_lt (lt_of_le_of_lt (Real.exp_pos _).le hcard_gt)]
  have hphi_gt : max y 0 < stackPhi G o c (m : ℝ) := by
    rw [stackPhi_natCast]
    have hmul := mul_lt_mul_of_pos_left hlog (show (0 : ℝ) < 2 / c by positivity)
    rwa [show (2 / c) * ((c / 2) * max y 0) = max y 0 by field_simp] at hmul
  linarith [le_max_left y 0]
theorem stackPhiInv_nonneg (c y : ℝ) : 0 ≤ stackPhiInv G o c y := by
  rw [stackPhiInv_def]; split_ifs <;> positivity
theorem stackPhiInv_mono [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    {c : ℝ} (hc : 0 < c) : Monotone (stackPhiInv G o c) := by
  intro y₁ y₂ hy
  by_cases hy₁ : 0 ≤ y₁
  · have hy₂ : 0 ≤ y₂ := hy₁.trans hy
    rw [stackPhiInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hy₁ h,
      stackPhiInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hy₂ h, Nat.cast_le]
    exact csSup_le_csSup (bddAbove_stackPhi_sublevel G o hconn hc y₂)
      ⟨0, by simpa using hy₁⟩ fun m hm ↦ hm.trans hy
  · rw [stackPhiInv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy₁]
    exact stackPhiInv_nonneg G o c y₂
theorem stackPhiInv_tendsto_atTop [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    {c : ℝ} (hc : 0 < c) : Tendsto (stackPhiInv G o c) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨M, hM⟩ := exists_nat_ge (max b 0)
  refine ⟨stackPhi G o c (M : ℝ), fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y := (stackPhi_nonneg G o hc (M : ℝ)).trans hy
  rw [stackPhiInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hy0 h]
  have hle : M ≤ sSup {m : ℕ | stackPhi G o c (m : ℝ) ≤ y} :=
    le_csSup (bddAbove_stackPhi_sublevel G o hconn hc y) hy
  exact (le_max_left b 0).trans (hM.trans (Nat.cast_le.mpr hle))
/-- Exact Galois connection `stackPhi G o c m ≤ y ↔ m ≤ stackPhiInv G o c y` for `m : ℕ` and
`y ≥ 0`. -/
theorem le_stackPhiInv_iff [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    {c : ℝ} (hc : 0 < c) (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (m : ℝ) ≤ stackPhiInv G o c y ↔ stackPhi G o c (m : ℝ) ≤ y := by
  rw [stackPhiInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h, Nat.cast_le]
  let S := {n : ℕ | stackPhi G o c (n : ℝ) ≤ y}
  have hne : S.Nonempty := ⟨0, by simpa [S] using hy⟩
  have hbdd : BddAbove S := bddAbove_stackPhi_sublevel G o hconn hc y
  have hsup_mem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  exact ⟨fun hle ↦ (stackPhi_mono G o hc (Nat.cast_le.mpr hle)).trans hsup_mem,
    fun hm ↦ le_csSup hbdd hm⟩
/-- Volume upper bound `|B_G(stackPhiInv G o c y)| ≤ exp((c / 2) * y)` for all `y ≥ 0`. -/
theorem ncard_realMetricBall_stackPhiInv_le [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 ≤ y) :
    ((realMetricBall G o (stackPhiInv G o c y)).ncard : ℝ) ≤ Real.exp ((c / 2) * y) := by
  let S := {n : ℕ | stackPhi G o c (n : ℝ) ≤ y}
  have hsup_mem : sSup S ∈ S :=
    Nat.sSup_mem ⟨0, by simpa [S] using hy⟩ (bddAbove_stackPhi_sublevel G o hconn hc y)
  have hinv_eq : stackPhiInv G o c y = ((sSup S : ℕ) : ℝ) := by
    rw [stackPhiInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
  rw [hinv_eq, realMetricBall_natCast]
  have hphi : (2 / c) * Real.log ((G.metricBall o (sSup S)).ncard : ℝ) ≤ y := by
    simpa [S, stackPhi_natCast] using hsup_mem
  have hlog : Real.log ((G.metricBall o (sSup S)).ncard : ℝ) ≤ (c / 2) * y := by
    have hmul := mul_le_mul_of_nonneg_left hphi (show (0 : ℝ) ≤ c / 2 by positivity)
    rwa [show (c / 2) * ((2 / c) * Real.log ((G.metricBall o (sSup S)).ncard : ℝ)) =
      Real.log ((G.metricBall o (sSup S)).ncard : ℝ) by field_simp] at hmul
  have hpos : (0 : ℝ) < ((G.metricBall o (sSup S)).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (G.finite_metricBall o (sSup S))).mpr
      ⟨o, G.self_mem_metricBall o (sSup S)⟩
  rwa [← Real.log_le_iff_le_exp hpos]
/-- **Proposition 3**: if `E[log |B_G(X)|] < ∞`, then for every
subcritical `p < p_c(G □ hasse ℤ)`, there exist `c > 0` (the two-point exponential decay rate) and
monotone nonnegative `φ, ψ : ℝ → ℝ` (`stackPhi G o c`, `stackPhiInv G o c`) with `ψ → ∞`,
`E[φ(X)] < ∞`, `(m : ℝ) ≤ ψ y ↔ φ m ≤ y`, and `∑_{n ≥ 1} |B_G(ψ(n + L))| e^{-cn} < ∞` for every
`L : ℕ`. -/
theorem exists_stackPhi_of_integrable_log_ball [G.LocallyFinite] [Infinite V]
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) {μ : Measure ℕ+}
    (hint : Integrable (fun k : ℕ+ ↦ Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)) μ)
    {p : unitInterval} (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) :
    ∃ (c : ℝ) (φ ψ : ℝ → ℝ),
      0 < c ∧
      (∀ x y : V × ℤ,
        (G □ hasse ℤ).bondTwoPoint p x y ≤ Real.exp (-c * ((G □ hasse ℤ).dist x y : ℝ))) ∧
      Monotone φ ∧ (∀ r : ℝ, 0 ≤ φ r) ∧
      Monotone ψ ∧ (∀ y : ℝ, 0 ≤ ψ y) ∧ Tendsto ψ atTop atTop ∧
      Integrable (fun k : ℕ+ ↦ φ (k : ℝ)) μ ∧
      (∀ (m : ℕ) {y : ℝ}, 0 ≤ y → ((m : ℝ) ≤ ψ y ↔ φ (m : ℝ) ≤ y)) ∧
      ∀ L : ℕ, Summable (fun m : ℕ ↦
        ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
          Real.exp (-c * ((m + 1 : ℕ) : ℝ))) := by
  have hconn_prod : (G □ hasse ℤ).Connected := hconn.boxProd connected_hasse_int
  have hqt_prod : (G □ hasse ℤ).IsQuasiTransitive := hqt.boxProd isQuasiTransitive_hasse_int
  obtain ⟨c, hc, hdecay⟩ :=
    exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive
      (G □ hasse ℤ) hconn_prod hqt_prod (o, 0) hp
  refine ⟨c, stackPhi G o c, stackPhiInv G o c, hc, hdecay,
    stackPhi_mono G o hc, stackPhi_nonneg G o hc,
    stackPhiInv_mono G o hconn hc, stackPhiInv_nonneg G o c,
    stackPhiInv_tendsto_atTop G o hconn hc, ?_,
    le_stackPhiInv_iff G o hconn hc, fun L ↦ ?_⟩
  · have heq : (fun k : ℕ+ ↦ stackPhi G o c (k : ℝ)) =
        fun k : ℕ+ ↦ (2 / c) * Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ) := by
      ext k; exact stackPhi_natCast G o c (k : ℕ)
    rw [heq]; exact hint.const_mul (2 / c)
  · have hgeom : Summable (fun m : ℕ ↦
        Real.exp ((c / 2) * (L : ℝ)) * (Real.exp (-(c / 2))) ^ (m + 1)) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective Nat.succ_injective).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hy : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + (L : ℝ) := by positivity
    have hball := ncard_realMetricBall_stackPhiInv_le G o hconn hc hy
    calc ((realMetricBall G o (stackPhiInv G o c (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
            Real.exp (-c * ((m + 1 : ℕ) : ℝ))
        ≤ Real.exp ((c / 2) * (((m + 1 : ℕ) : ℝ) + (L : ℝ))) *
            Real.exp (-c * ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hball (Real.exp_pos _).le
      _ = Real.exp ((c / 2) * (L : ℝ)) * (Real.exp (-(c / 2))) ^ (m + 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
end StackPhi
/-! ### 5. Walk Suffixes, Finite-Reinforced Cluster Reduction, and Cone Containment -/
section StackClusterHelpers
/-- Suffix of a walk from `U` to `v ∉ U` whose edges never have both endpoints in `U`. -/
theorem walk_suffix_no_edgeIn {W : Type*} (H : SimpleGraph W) (U : Set W) :
    ∀ {u v : W} (w : H.Walk u v), u ∈ U → v ∉ U →
      ∃ (x : W) (p : H.Walk x v), x ∈ U ∧
        p.edges ⊆ w.edges ∧ (∀ e ∈ p.edges, ¬ (∀ y ∈ e, y ∈ U)) := by
  intro u v w hu hv
  have hgen : ∀ (n : ℕ) {u : W} (w : H.Walk u v), w.length ≤ n → u ∈ U →
      ∃ (x : W) (p : H.Walk x v), x ∈ U ∧
        p.edges ⊆ w.edges ∧ (∀ e ∈ p.edges, ¬ (∀ y ∈ e, y ∈ U)) := by
    intro n; induction n with
    | zero =>
      intro u w hlen hu; cases w with
      | nil => exact False.elim (hv hu)
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u w hlen hu; cases w with
      | nil => exact False.elim (hv hu)
      | @cons a b c hab q =>
        have hqlen : q.length ≤ n := by simp only [Walk.length_cons] at hlen; omega
        by_cases hb : b ∈ U
        · obtain ⟨x, p, hx, hsub, hno⟩ := ih q hqlen hb
          exact ⟨x, p, hx,
            List.Subset.trans hsub (List.subset_cons_of_subset _ (List.Subset.refl _)), hno⟩
        · classical
          by_cases hqU : ∃ z ∈ q.support, z ∈ U
          · obtain ⟨z, hz, hzU⟩ := hqU
            have hdrop_len : (q.dropUntil z hz).length ≤ n :=
              (Walk.length_dropUntil_le_length q hz).trans hqlen
            obtain ⟨x, p, hx, hsub, hno⟩ := ih (q.dropUntil z hz) hdrop_len hzU
            exact ⟨x, p, hx, List.Subset.trans hsub
              (List.Subset.trans (q.edges_dropUntil_subset_edges hz)
                (List.subset_cons_of_subset _ (List.Subset.refl _))), hno⟩
          · refine ⟨u, Walk.cons hab q, hu, List.Subset.refl _, fun e he hall ↦ ?_⟩
            rcases List.mem_cons.mp he with rfl | heq
            · exact hb (hall b (Sym2.mem_mk_right u b))
            · induction e using Sym2.ind with | _ y₁ y₂ =>
              exact hqU ⟨y₁, q.mem_support_of_mem_edges heq (Sym2.mem_mk_left y₁ y₂),
                hall y₁ (Sym2.mem_mk_left y₁ y₂)⟩
  exact hgen w.length w le_rfl hu
theorem exists_cone_contains_finset_endpoints {V : Type*} (G : SimpleGraph V) (o : V)
    (hconn : G.Connected) {ψ : ℝ → ℝ} (hψ_tend : Tendsto ψ atTop atTop)
    (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k₀ : ℤ) (D : Finset (G □ hasse ℤ).edgeSet) :
    ∃ K : ℤ, k₀ ≤ K ∧ ∀ k : ℤ, K ≤ k →
      ∀ e ∈ D, edgeInRegion (stackDownCone G o ψ L l₀ Λ k) e := by
  classical
  let Vset : Finset (V × ℤ) := D.biUnion fun e ↦ e.1.toFinset
  have hbound : ∃ (R H : ℕ), ∀ x ∈ Vset, x.1 ∈ G.metricBall o R ∧ x.2 ≤ (H : ℤ) := by
    refine ⟨Vset.sup fun x ↦ G.dist o x.1, Vset.sup fun x ↦ x.2.natAbs, fun x hx ↦ ?_⟩
    exact ⟨mem_metricBall_iff.mpr ((hconn o x.1).coe_dist_eq_edist ▸
        Nat.cast_le.mpr (Finset.le_sup (f := fun x : V × ℤ ↦ G.dist o x.1) hx)),
      Int.le_natAbs.trans (Int.ofNat_le.mpr
        (Finset.le_sup (f := fun x : V × ℤ ↦ x.2.natAbs) hx))⟩
  obtain ⟨R, H, hx_bdd⟩ := hbound
  obtain ⟨y₀, hy₀⟩ := tendsto_atTop_atTop.mp hψ_tend (R : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_ge (max (y₀ - (L : ℝ) - 1) 0)
  have hψ_ge : (R : ℝ) ≤ ψ ((n : ℝ) + (L : ℝ) + 1) :=
    hy₀ _ (by linarith [le_max_left (y₀ - (L : ℝ) - 1) 0, hn])
  obtain ⟨K_nat, hK_nat⟩ :=
    exists_nat_ge (max 0 ((H : ℤ) + (l₀ : ℤ) + (n : ℤ) - stackCenter Λ k₀))
  refine ⟨k₀ + (K_nat : ℤ), by omega, fun k hk e heD x hx ↦ ?_⟩
  have hxV : x ∈ Vset := Finset.mem_biUnion.mpr ⟨e, heD, Sym2.mem_toFinset.mpr hx⟩
  obtain ⟨hxR, hxH⟩ := hx_bdd x hxV
  rw [mem_stackDownCone]
  refine ⟨n, realMetricBall_mono G hψ_ge (by rwa [realMetricBall_natCast]), ?_⟩
  have hsub1 : 2 * (k - k₀) ≤ stackCenter Λ k - stackCenter Λ k₀ :=
    stackCenter_sub_ge Λ (by omega)
  have hK_le : (H : ℤ) + (l₀ : ℤ) + (n : ℤ) - stackCenter Λ k₀ ≤ (K_nat : ℤ) :=
    (le_max_right _ _).trans (by exact_mod_cast hK_nat)
  omega
/-- If an infinite open cluster at `v` can only use reinforced edges inside a finite edge set `E₀`,
then some vertex of `{v}
    ∪ endpoints(E₀)` has an infinite open cluster using only edges outside `R`. -/
theorem exists_outside_inf_cluster_of_finite_reinforced {W : Type*} {H : SimpleGraph W}
    (R : Set W) {E₀ : Set H.edgeSet} (hE₀ : E₀.Finite) {v : W}
    {ω : H.edgeSet → Bool} (hinf : ω ∈ H.bondInfClusterEvent v)
    (h_edge_in : ∀ e : H.edgeSet, edgeInRegion R e →
      (∀ x ∈ e.1, (H.bondOpenGraph ω).Reachable v x) → e ∈ E₀) :
    ∃ x ∈ insert v {u : W | ∃ e ∈ E₀, u ∈ e.1},
      Set.Infinite {y : W | ∃ p : (H.bondOpenGraph ω).Walk x y,
        ∀ a ∈ p.edges, ∃ ha : a ∈ H.edgeSet, ¬ edgeInRegion R ⟨a, ha⟩} := by
  classical
  let V₀ : Set W := insert v {u : W | ∃ e ∈ E₀, u ∈ e.1}
  have hV₀_fin : V₀.Finite := Set.Finite.insert v ((hE₀.biUnion fun e _ ↦
    (e.1.toFinset).finite_toSet).subset fun u ⟨e, he, hue⟩ ↦
      Set.mem_biUnion he (Sym2.mem_toFinset.mpr hue))
  let C_S : W → Set W := fun x ↦
    {y : W | ∃ p : (H.bondOpenGraph ω).Walk x y,
      ∀ a ∈ p.edges, ∃ ha : a ∈ H.edgeSet, ¬ edgeInRegion R ⟨a, ha⟩}
  have hcov : H.bondCluster ω v ⊆ ⋃ x ∈ V₀, C_S x := by
    intro y ⟨p⟩
    have hwalk_last : ∀ (n : ℕ) {u : W} (q : (H.bondOpenGraph ω).Walk u y),
        q.length ≤ n → (H.bondOpenGraph ω).Reachable v u → u ∈ V₀ →
        ∃ x ∈ V₀, y ∈ C_S x := by
      intro n; induction n with
      | zero =>
        intro u q; cases q with
        | nil => intro _ _ huV; exact ⟨_, huV, Walk.nil, fun _ ha ↦ by cases ha⟩
        | cons _ _ => intro hlen; simp at hlen
      | succ n ih =>
        intro u q; cases q with
        | nil => intro _ _ huV; exact ⟨_, huV, Walk.nil, fun _ ha ↦ by cases ha⟩
        | @cons _ b c hab q' =>
          intro hlen hvu huV
          have hvb : (H.bondOpenGraph ω).Reachable v b := hvu.trans (Adj.reachable hab)
          have haH : s(u, b) ∈ H.edgeSet := H.mem_edgeSet.mpr hab.1
          have hq'len : q'.length ≤ n := by simp only [Walk.length_cons] at hlen; omega
          by_cases hreg : edgeInRegion R ⟨s(u, b), haH⟩
          · have he0 : ⟨s(u, b), haH⟩ ∈ E₀ := h_edge_in ⟨s(u, b), haH⟩ hreg fun z hz ↦ by
              rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [hvu, hvb]
            exact ih q' hq'len hvb (Set.mem_insert_of_mem _ ⟨_, he0, Sym2.mem_mk_right u b⟩)
          · by_cases hq' : ∃ a' ∈ q'.edges, ∃ ha' : a' ∈ H.edgeSet, edgeInRegion R ⟨a', ha'⟩
            · have h_first : ∀ (m : ℕ) {u₁ : W} (r : (H.bondOpenGraph ω).Walk u₁ y),
                  r.length ≤ m → m ≤ n → (H.bondOpenGraph ω).Reachable v u₁ →
                  (∃ a' ∈ r.edges, ∃ ha' : a' ∈ H.edgeSet, edgeInRegion R ⟨a', ha'⟩) →
                  ∃ x ∈ V₀, y ∈ C_S x := by
                intro m; induction m with
                | zero =>
                  intro u₁ r; cases r with
                  | nil => intro _ _ _ hr; rcases hr with ⟨_, ha, _⟩; cases ha
                  | cons _ _ => intro hm; simp at hm
                | succ m ihm =>
                  intro u₁ r; cases r with
                  | nil => intro _ _ _ hr; rcases hr with ⟨_, ha, _⟩; cases ha
                  | @cons _ x₂ x₃ hx₁ r' =>
                    intro hm hmn hvu₁ hr
                    have hvx₂ : (H.bondOpenGraph ω).Reachable v x₂ := hvu₁.trans (Adj.reachable hx₁)
                    have hxH : s(u₁, x₂) ∈ H.edgeSet := H.mem_edgeSet.mpr hx₁.1
                    have hr'len : r'.length ≤ m := by simp only [Walk.length_cons] at hm; omega
                    by_cases hreg₁ : edgeInRegion R ⟨s(u₁, x₂), hxH⟩
                    · have he0 : ⟨s(u₁, x₂), hxH⟩ ∈ E₀ :=
                        h_edge_in ⟨s(u₁, x₂), hxH⟩ hreg₁ fun z hz ↦ by
                          rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [hvu₁, hvx₂]
                      exact ih r' (hr'len.trans (by omega)) hvx₂
                        (Set.mem_insert_of_mem _ ⟨_, he0, Sym2.mem_mk_right u₁ x₂⟩)
                    · refine ihm r' hr'len (by omega) hvx₂ ?_
                      rcases hr with ⟨a', ha', ha'H, hreg'⟩
                      rcases List.mem_cons.mp ha' with rfl | ha''
                      · exact False.elim (hreg₁ hreg')
                      · exact ⟨a', ha'', ha'H, hreg'⟩
              exact h_first q'.length q' le_rfl hq'len hvb hq'
            · refine ⟨u, huV, Walk.cons hab q', fun a' ha' ↦ ?_⟩
              rcases List.mem_cons.mp ha' with rfl | ha''
              · exact ⟨haH, hreg⟩
              · have hopen := q'.edges_subset_edgeSet ha''; rw [bondOpenGraph_edgeSet] at hopen
                exact ⟨hopen.1, fun hreg' ↦ hq' ⟨a', ha'', hopen.1, hreg'⟩⟩
    obtain ⟨x, hxV, hxC⟩ := hwalk_last p.length p le_rfl (Reachable.refl v) (Set.mem_insert _ _)
    exact Set.mem_biUnion hxV hxC
  have hinfU : (⋃ x ∈ V₀, C_S x).Infinite := hinf.mono hcov
  by_contra! hfin
  exact hinfU (hV₀_fin.biUnion hfin)
/-- Under subcritical `p < p_c(G □ hasse ℤ)`, almost surely no vertex has an infinite open
cluster using only unreinforced edges outside `R`. -/
theorem ae_not_outside_inf_cluster {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (o : V) (R : Set (V × ℤ)) {p q : unitInterval}
    (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) :
    ∀ᵐ ω ∂(inhomBondMeasure (G □ hasse ℤ) R p q),
      ∀ x : V × ℤ, ¬ Set.Infinite {y : V × ℤ | ∃ walk : ((G □ hasse ℤ).bondOpenGraph ω).Walk x y,
        ∀ a ∈ walk.edges, ∃ ha : a ∈ (G □ hasse ℤ).edgeSet, ¬ edgeInRegion R ⟨a, ha⟩} := by
  classical
  have _ : Countable V := hconn.countable_of_locallyFinite
  have hconn_prod : (G □ hasse ℤ).Connected := hconn.boxProd connected_hasse_int
  refine ae_all_iff.mpr fun x ↦ ?_
  let S : Set (G □ hasse ℤ).edgeSet := {e | ¬ edgeInRegion R e}
  have hS_disj : Disjoint S {e : (G □ hasse ℤ).edgeSet | edgeInRegion R e} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2
  let H (η : S → Bool) : SimpleGraph (V × ℤ) :=
    { Adj := fun u v ↦ ∃ (h : (G □ hasse ℤ).Adj u v)
        (hs : ⟨s(u, v), (G □ hasse ℤ).mem_edgeSet.mpr h⟩ ∈ S),
        η ⟨⟨s(u, v), (G □ hasse ℤ).mem_edgeSet.mpr h⟩, hs⟩ = true
      symm := ⟨fun u v hadj ↦ by
        obtain ⟨h, hs, hη⟩ := hadj
        have hs' : ⟨s(v, u), (G □ hasse ℤ).mem_edgeSet.mpr h.symm⟩ ∈ S := by
          simpa only [Sym2.eq_swap] using hs
        have hswap : (⟨⟨s(v, u), (G □ hasse ℤ).mem_edgeSet.mpr h.symm⟩, hs'⟩ : S) =
            ⟨⟨s(u, v), (G □ hasse ℤ).mem_edgeSet.mpr h⟩, hs⟩ := by ext1; ext1; exact Sym2.eq_swap
        exact ⟨h.symm, hs', hswap ▸ hη⟩⟩
      loopless := ⟨fun v hadj ↦ by
        obtain ⟨h, _, _⟩ := hadj
        exact (G □ hasse ℤ).loopless.irrefl v h⟩ }
  let Ev_S : Set (S → Bool) := {η | Set.Infinite {y : V × ℤ | (H η).Reachable x y}}
  have hEv_eq : S.domRestrict ⁻¹' Ev_S =
      {ω : (G □ hasse ℤ).edgeSet → Bool |
        Set.Infinite {y : V × ℤ | ∃ walk : ((G □ hasse ℤ).bondOpenGraph ω).Walk x y,
          ∀ a ∈ walk.edges, ∃ ha : a ∈ (G □ hasse ℤ).edgeSet, ¬ edgeInRegion R ⟨a, ha⟩}} := by
    ext ω; simp only [Set.mem_preimage, Ev_S, Set.mem_ofPred_eq]
    refine Iff.of_eq (congrArg Set.Infinite ?_); ext y; constructor
    · rintro ⟨w⟩; refine ⟨w.transfer ((G □ hasse ℤ).bondOpenGraph ω) fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · refine Sym2.ind (fun u v huv ↦ ?_) a (w.edges_subset_edgeSet ha)
        rcases huv with ⟨hadj, _, htrue⟩; rw [bondOpenGraph_edgeSet]
        exact ⟨(G □ hasse ℤ).mem_edgeSet.mpr hadj, htrue⟩
      · rw [Walk.edges_transfer] at ha
        refine Sym2.ind (fun u v huv ↦ ?_) a (w.edges_subset_edgeSet ha)
        rcases huv with ⟨hadj, hs, _⟩; exact ⟨(G □ hasse ℤ).mem_edgeSet.mpr hadj, hs⟩
    · rintro ⟨w, hw⟩; refine ⟨w.transfer (H (S.domRestrict ω)) fun a ha ↦ ?_⟩
      induction a using Sym2.ind with | _ u v =>
      obtain ⟨haG, hnot⟩ := hw s(u, v) ha
      have hopen := w.edges_subset_edgeSet ha; rw [bondOpenGraph_edgeSet] at hopen
      exact ⟨(G □ hasse ℤ).mem_edgeSet.mp haG, hnot, hopen.2⟩
  have hEv_char : Ev_S = ⋂ N : ℕ, ⋃ (k : ℕ) (w : Fin (k + 1) → V × ℤ)
      (_ : w 0 = x) (_ : (N : ℕ∞) ≤ (G □ hasse ℤ).edist x (w (Fin.last k))),
      ⋂ j : Fin k, {η : S → Bool | (H η).Adj (w j.castSucc) (w j.succ)} := by
    ext η; simp only [Ev_S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro hinf N
      have hne : ({y : V × ℤ | (H η).Reachable x y} \ (G □ hasse ℤ).metricBall x N).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hinf (((G □ hasse ℤ).finite_metricBall x N).subset hemp)
      obtain ⟨y, ⟨⟨w⟩, hy_not⟩⟩ := hne
      have hy_ge : (N : ℕ∞) ≤ (G □ hasse ℤ).edist x y := by
        rw [mem_metricBall_iff] at hy_not; exact (lt_of_not_ge hy_not).le
      refine ⟨w.length, fun i ↦ w.getVert i, w.getVert_zero, by simpa using hy_ge, fun j ↦ ?_⟩
      simpa only [Fin.val_castSucc, Fin.val_succ] using w.adj_getVert_succ j.isLt
    · intro hall hfin
      obtain ⟨N, hN⟩ := exists_nat_gt (hfin.toFinset.sup fun y ↦ (G □ hasse ℤ).dist x y)
      obtain ⟨k, w, hw0, hwd, hadj⟩ := hall N
      have hreach : (H η).Reachable (w 0) (w (Fin.last k)) := by
        have hstep : ∀ m : ℕ, (hm : m ≤ k) →
            (H η).Reachable (w 0) (w ⟨m, Nat.lt_succ_of_le hm⟩) := by
          intro m; induction m with
          | zero => intro _; exact Reachable.refl _
          | succ m ih => intro hm; exact (ih (Nat.le_of_lt hm)).trans (Adj.reachable (hadj ⟨m, hm⟩))
        simpa [Fin.last] using hstep k le_rfl
      rw [hw0] at hreach
      have hdist_le : (G □ hasse ℤ).edist x (w (Fin.last k)) < (N : ℕ∞) := by
        rw [← (hconn_prod x (w (Fin.last k))).coe_dist_eq_edist]
        exact_mod_cast (Finset.le_sup (f := (G □ hasse ℤ).dist x)
          (hfin.mem_toFinset.mpr hreach)).trans_lt hN
      exact not_lt_of_ge hwd hdist_le
  have hm_EvS : MeasurableSet Ev_S := by
    rw [hEv_char]
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦ ?_
    let u := w j.castSucc; let v := w j.succ
    by_cases huv : (G □ hasse ℤ).Adj u v
    · by_cases hs : ⟨s(u, v), (G □ hasse ℤ).mem_edgeSet.mpr huv⟩ ∈ S
      · rw [show {η : S → Bool | (H η).Adj u v} =
            {η | η ⟨⟨s(u, v), (G □ hasse ℤ).mem_edgeSet.mpr huv⟩, hs⟩ = true} by
          ext η; simp only [H, Set.mem_ofPred_eq]
          exact ⟨fun ⟨_, _, hη⟩ ↦ hη, fun hη ↦ ⟨huv, hs, hη⟩⟩]
        exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
      · rw [show {η : S → Bool | (H η).Adj u v} = ∅ by
          ext η; simp only [H, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hs', _⟩; exact hs hs']
        exact MeasurableSet.empty
    · rw [show {η : S → Bool | (H η).Adj u v} = ∅ by
        ext η; simp only [H, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨huv', _⟩; exact huv huv']
      exact MeasurableSet.empty
  have hsub_hom : S.domRestrict ⁻¹' Ev_S ⊆ (G □ hasse ℤ).bondInfClusterEvent x := by
    rw [hEv_eq]; intro ω hinf; refine hinf.mono fun y hy ↦ ?_
    obtain ⟨w, _⟩ := hy; exact ⟨w⟩
  have h0_hom : ((G □ hasse ℤ).bondMeasure p).real (S.domRestrict ⁻¹' Ev_S) = 0 := by
    refine le_antisymm ((measureReal_mono hsub_hom).trans_eq ?_) measureReal_nonneg
    rw [← bondTheta_def]
    exact SimpleGraph.bondTheta_eq_zero_of_lt_bondCritProb (G □ hasse ℤ) hconn_prod hp x
  have h0_inhom : (inhomBondMeasure (G □ hasse ℤ) R p q).real (S.domRestrict ⁻¹' Ev_S) = 0 := by
    rwa [inhomBondMeasure_real_eq_bondMeasure_of_outside_region (G □ hasse ℤ) hS_disj hm_EvS p q]
  rw [ae_iff, show {ω : (G □ hasse ℤ).edgeSet → Bool | ¬ ¬ Set.Infinite _}
      = S.domRestrict ⁻¹' Ev_S by
    rw [hEv_eq]; ext; simp]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0_inhom
/-- Shared finality helper: if `inhomBondMeasure (G □ hasse ℤ) R p q` almost surely has a finite
set `E₀(ω)` containing all reinforced edges reachable from `(o, 0)`, and `p < p_c`, then
`inhomBondTheta (G □ hasse ℤ) R p q (o, 0) = 0`. -/
theorem inhomBondTheta_eq_zero_of_ae_finite_reinforced {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (o : V) (R : Set (V × ℤ)) {p q : unitInterval}
    (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0))
    (hfin_ae : ∀ᵐ ω ∂(inhomBondMeasure (G □ hasse ℤ) R p q),
      ∃ E₀ : Set (G □ hasse ℤ).edgeSet, E₀.Finite ∧
        ∀ e : (G □ hasse ℤ).edgeSet, edgeInRegion R e →
          (∀ x ∈ e.1, ((G □ hasse ℤ).bondOpenGraph ω).Reachable (o, 0) x) → e ∈ E₀) :
    inhomBondTheta (G □ hasse ℤ) R p q (o, 0) = 0 := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  have hae_no_out := ae_not_outside_inf_cluster G hconn o R (q := q) hp
  have hnull : inhomBondMeasure (G □ hasse ℤ) R p q ((G □ hasse ℤ).bondInfClusterEvent (o, 0))
      = 0 := by
    have hae_not : ∀ᵐ ω ∂(inhomBondMeasure (G □ hasse ℤ) R p q),
        ω ∉ (G □ hasse ℤ).bondInfClusterEvent (o, 0) := by
      filter_upwards [hfin_ae, hae_no_out] with ω ⟨E₀, hE₀, h_edge⟩ hno hinf
      obtain ⟨x, _, hx_inf⟩ := exists_outside_inf_cluster_of_finite_reinforced R hE₀ hinf h_edge
      exact hno x hx_inf
    have h0 := ae_iff.mp hae_not
    convert h0 using 2; ext ω; simp
  rw [inhomBondTheta_def, measureReal_def, hnull, ENNReal.toReal_zero]
end StackClusterHelpers
end Papers.arxiv_2406_08614
