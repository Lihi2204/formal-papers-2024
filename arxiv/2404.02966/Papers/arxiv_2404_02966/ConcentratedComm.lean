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

public import Papers.arxiv_2404_02966.ConcentratedHam
public import Papers.arxiv_2404_02966.MagnusLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nested Commutators of Concentrated `1`-Local Hamiltonians

This module proves Lemma `lem:commutators-between-1-local-Ham` from Appendix D of
`arXiv:2404.02966`, together with its explicit site-decomposition engine needed for
`cor:Omega-structure-geometrically-local` in Appendix E.

## Main definitions

* `Papers.arxiv_2404_02966.intervalSupp`: the contiguous lattice interval
  `[a, a + q + R) ∩ Lattice n` of cardinality at most `q + R`.
* `approxIterCommSite`: explicit finite truncation of a `q`-fold nested commutator
  `rightIterComm q` grouped by the minimum site of its connected support union.

## Main results

* `exists_site_decomp_of_isConcentratedHam_one`: site-and-radius decomposition of any
  `H ∈ H(c, κ, 1, 1)`.
* `approx_iterated_lie_of_site_decomp`: explicit truncation `V = ∑ i ∈ Lattice n, V_i` of
  `rightIterComm q H` with `V ∈ H(c_q, 2^q κ, q, 1)`, each `V_i` supported on
  `intervalSupp n q R i` (at most `q + R` qubits), and exponential error
  `O(n * exp (-R / (4 * κ)))`.
* `approx_iterated_lie_concentrated_one_local`: Lemma `lem:commutators-between-1-local-Ham`
  (Appendix D, lines 916–977).
-/

public section

noncomputable section

open Complex Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section SiteDecompositionAndGeometry

/-- Every concentrated `1`-local Hamiltonian `H ∈ H(c, κ, 1, 1)` admits an explicit site-and-radius
decomposition `H = ∑ i ∈ Lattice n, ∑' r, f i r` with `SupportedOn n (ball n i r) (f i r)` and
`‖f i r‖ ≤ c * exp (-r / κ)`. -/
lemma exists_site_decomp_of_isConcentratedHam_one {n : ℕ} {c κ : ℝ} {H : QubitOp n}
    (hc : 0 ≤ c) (hH : IsConcentratedHam n c κ 1 1 H) :
    ∃ f : ℕ → ℕ → QubitOp n,
      (∀ i ∈ Lattice n, ∀ r : ℕ,
        SupportedOn n (ball n i r) (f i r) ∧ ‖f i r‖ ≤ c * Real.exp (-(r : ℝ) / κ)) ∧
      H = ∑ i ∈ Lattice n, ∑' r : ℕ, f i r := by
  classical
  rcases isConcentratedHam_iff.mp hH with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  have h1 : ∀ μ : Fin m, ∃ (i : ℕ) (g : ℕ → QubitOp n),
      i ∈ Lattice n ∧ S μ = {i} ∧ HasSum g (Hterm μ) ∧
      ∀ r : ℕ, SupportedOn n (ball n i r) (g r) ∧ ‖g r‖ ≤ c * Real.exp (-(r : ℝ) / κ) := by
    intro μ
    rcases isConcentratedString_iff.mp (hstr μ) with ⟨centers, factors, hlat, hS, hprod, hfac⟩
    rcases isConcentrated_iff.mp (hfac 0) with ⟨g, hsum, hg⟩
    refine ⟨centers 0, g, hlat 0, ?_, ?_, hg⟩
    · rw [hS]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ => by rw [Fin.eq_zero j] at hj; exact hj.symm, fun h => ⟨0, h.symm⟩⟩
    · have hEq : Hterm μ = factors 0 := by rw [hprod]; simp [List.ofFn_succ]
      rwa [hEq]
  choose center g hlat hS hsum hg using h1
  let f : ℕ → ℕ → QubitOp n := fun i r =>
    ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => center μ = i), a μ • g μ r
  refine ⟨f, fun i hi r => ⟨?_, ?_⟩, ?_⟩
  · refine supportedOn_sum (ball_subset_lattice n i r) fun μ hμ => ?_
    have hci : center μ = i := (Finset.mem_filter.mp hμ).2
    rw [← hci]
    exact (hg μ r).1.smul_real (a μ)
  · have hfilt_eq : Finset.univ.filter (fun μ : Fin m => center μ = i) =
        Finset.univ.filter (fun μ : Fin m => i ∈ S μ) := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS μ, Finset.mem_singleton]
      exact eq_comm
    calc ‖f i r‖
        ≤ ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => center μ = i), ‖a μ • g μ r‖ :=
          norm_sum_le _ _
      _ ≤ ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => center μ = i),
            |a μ| * (c * Real.exp (-(r : ℝ) / κ)) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hg μ r).2 (abs_nonneg _)
      _ = (∑ μ ∈ Finset.univ.filter (fun μ : Fin m => i ∈ S μ), |a μ|) *
            (c * Real.exp (-(r : ℝ) / κ)) := by rw [← Finset.sum_mul, hfilt_eq]
      _ ≤ 1 * (c * Real.exp (-(r : ℝ) / κ)) :=
          mul_le_mul_of_nonneg_right (hdeg i hi) (by positivity)
      _ = c * Real.exp (-(r : ℝ) / κ) := one_mul _
  · have hf_sum : ∀ i ∈ Lattice n,
        ∑' r : ℕ, f i r =
          ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => center μ = i), a μ • Hterm μ := by
      intro i _
      exact (hasSum_sum fun μ _ => (hsum μ).const_smul (a μ)).tsum_eq
    rw [Finset.sum_congr rfl hf_sum]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Lattice n)
      (g := center) (fun μ _ => hlat μ) (fun μ => a μ • Hterm μ)).symm

/-- The contiguous lattice interval `[a, a + q + R) ∩ Lattice n`, containing at most `q + R`
sites. -/
def intervalSupp (n q R a : ℕ) : Finset ℕ :=
  (Lattice n).filter (fun x => a ≤ x ∧ x < a + q + R)

lemma intervalSupp_subset_lattice (n q R a : ℕ) : intervalSupp n q R a ⊆ Lattice n := by
  unfold intervalSupp; exact Finset.filter_subset _ _

lemma intervalSupp_mono_q {n q₁ q₂ R a : ℕ} (hq : q₁ ≤ q₂) :
    intervalSupp n q₁ R a ⊆ intervalSupp n q₂ R a := by
  intro x hx
  unfold intervalSupp at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, by omega⟩

lemma card_intervalSupp_le (n q R a : ℕ) : (intervalSupp n q R a).card ≤ q + R := by
  have hsub : intervalSupp n q R a ⊆ Finset.Ico a (a + q + R) := by
    intro x hx
    unfold intervalSupp at hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_Ico.mpr hx.2
  calc (intervalSupp n q R a).card
      ≤ (Finset.Ico a (a + q + R)).card := Finset.card_le_card hsub
    _ = q + R := by rw [Nat.card_Ico]; omega

/-- Union of the `q` balls `ball n (sites s) (rads s)`. -/
def ballUnion (n q : ℕ) (sites rads : Fin q → ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun s : Fin q => ball n (sites s) (rads s)

lemma ballUnion_subset_lattice (n q : ℕ) (sites rads : Fin q → ℕ) :
    ballUnion n q sites rads ⊆ Lattice n := by
  intro x hx
  unfold ballUnion at hx
  rcases Finset.mem_biUnion.mp hx with ⟨s, _, hxs⟩
  exact ball_subset_lattice n (sites s) (rads s) hxs

lemma mem_ballUnion_of_mem_ball {n q : ℕ} {sites rads : Fin q → ℕ} (s : Fin q) {x : ℕ}
    (hx : x ∈ ball n (sites s) (rads s)) : x ∈ ballUnion n q sites rads := by
  unfold ballUnion
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩

lemma site_mem_ballUnion {n q : ℕ} {sites rads : Fin q → ℕ} (s : Fin q) (hs : sites s ∈ Lattice n) :
    sites s ∈ ballUnion n q sites rads :=
  mem_ballUnion_of_mem_ball s (mem_ball.mpr ⟨Finset.mem_range.mp hs, by simp⟩)

/-- Geometric diameter condition satisfied by every nonvanishing `q`-fold nested commutator of
operators supported on `ball n (sites s) (rads s)`. -/
def isConnectedDiam (n q : ℕ) (sites rads : Fin q → ℕ) : Prop :=
  ∀ x ∈ ballUnion n q sites rads, ∀ y ∈ ballUnion n q sites rads,
    Nat.dist x y ≤ 2 * ∑ s : Fin q, rads s

private instance instDecidableIsConnectedDiam (n q : ℕ) (sites rads : Fin q → ℕ) :
    Decidable (isConnectedDiam n q sites rads) := by
  unfold isConnectedDiam; infer_instance

/-- Minimum site of `ballUnion n q sites rads` (or `0` if empty). -/
def minBallUnion (n q : ℕ) (sites rads : Fin q → ℕ) : ℕ :=
  if h : (ballUnion n q sites rads).Nonempty then (ballUnion n q sites rads).min' h else 0

lemma minBallUnion_mem_lattice {n q : ℕ} (hq : 1 ≤ q) {sites rads : Fin q → ℕ}
    (hlat : ∀ s, sites s ∈ Lattice n) :
    minBallUnion n q sites rads ∈ Lattice n := by
  have hne : (ballUnion n q sites rads).Nonempty :=
    ⟨sites ⟨0, hq⟩, site_mem_ballUnion ⟨0, hq⟩ (hlat ⟨0, hq⟩)⟩
  unfold minBallUnion
  simp only [hne, ↓reduceDIte]
  exact ballUnion_subset_lattice n q sites rads (Finset.min'_mem _ hne)

lemma ballUnion_subset_intervalSupp {n q R : ℕ} (hq : 1 ≤ q) {sites rads : Fin q → ℕ}
    (hlat : ∀ s, sites s ∈ Lattice n) (hconn : isConnectedDiam n q sites rads)
    (hR : 2 * ∑ s : Fin q, rads s ≤ R) :
    ballUnion n q sites rads ⊆ intervalSupp n q R (minBallUnion n q sites rads) := by
  have hne : (ballUnion n q sites rads).Nonempty :=
    ⟨sites ⟨0, hq⟩, site_mem_ballUnion ⟨0, hq⟩ (hlat ⟨0, hq⟩)⟩
  intro x hx
  unfold intervalSupp minBallUnion
  simp only [hne, ↓reduceDIte, Finset.mem_filter]
  set a := (ballUnion n q sites rads).min' hne
  have ha_mem : a ∈ ballUnion n q sites rads := Finset.min'_mem _ hne
  have hax : a ≤ x := Finset.min'_le _ x hx
  have hdist : Nat.dist a x ≤ R := (hconn a ha_mem x hx).trans hR
  have hx_lt : x < a + q + R := by
    have : x - a = Nat.dist a x := (Nat.dist_eq_sub_of_le hax).symm
    omega
  exact ⟨ballUnion_subset_lattice n q sites rads hx, hax, hx_lt⟩

/-- Support and diameter lemma for `rightIterComm q`: if each `O s` is supported on
`ball n (sites s) (rads s)`, then `rightIterComm q O` is supported on `ballUnion n q sites rads`,
and if `rightIterComm q O ≠ 0`, then `isConnectedDiam n q sites rads` holds. -/
lemma lie_iter_support_diam {n : ℕ} :
    ∀ (q : ℕ), 1 ≤ q →
      ∀ (sites rads : Fin q → ℕ) (O : Fin q → QubitOp n),
        (∀ s, sites s ∈ Lattice n) →
        (∀ s, SupportedOn n (ball n (sites s) (rads s)) (O s)) →
        SupportedOn n (ballUnion n q sites rads) (rightIterComm q O) ∧
        (rightIterComm q O ≠ 0 → isConnectedDiam n q sites rads) := by
  intro q hq
  induction q with
  | zero => omega
  | succ q ih =>
    intro sites rads O hlat hsupp
    cases q with
    | zero =>
      have hU : ballUnion n 1 sites rads = ball n (sites 0) (rads 0) := by
        ext x; simp [ballUnion]
      rw [rightIterComm_one, hU]
      refine ⟨hsupp 0, fun _ x hx y hy => ?_⟩
      rw [hU] at hx hy
      have hx' := (mem_ball.mp hx).2
      have hy' := (mem_ball.mp hy).2
      have htri : Nat.dist x y ≤ Nat.dist x (sites 0) + Nat.dist (sites 0) y :=
        Nat.dist.triangle_inequality x (sites 0) y
      rw [Nat.dist_comm x (sites 0)] at htri
      rw [Fin.sum_univ_one]
      omega
    | succ q =>
      let sites' : Fin (q + 1) → ℕ := fun s => sites s.succ
      let rads' : Fin (q + 1) → ℕ := fun s => rads s.succ
      let O' : Fin (q + 1) → QubitOp n := fun s => O s.succ
      have hIH := ih (Nat.succ_pos q) sites' rads' O' (fun s => hlat s.succ) (fun s => hsupp s.succ)
      have hU_eq : ballUnion n (q + 2) sites rads =
          ball n (sites 0) (rads 0) ∪ ballUnion n (q + 1) sites' rads' := by
        ext x
        simp only [ballUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
          Fin.exists_fin_succ, sites', rads']
      rw [rightIterComm_succ_succ, hU_eq]
      refine ⟨(hsupp 0).lie_union hIH.1, fun hne => ?_⟩
      have hO'_ne : rightIterComm (q + 1) O' ≠ 0 := fun h0 => by
        rw [h0, Ring.lie_def] at hne; simp at hne
      have hdiam' : isConnectedDiam n (q + 1) sites' rads' := hIH.2 hO'_ne
      have hnot_disj : ¬ Disjoint (ball n (sites 0) (rads 0))
          (ballUnion n (q + 1) sites' rads') := fun hdisj =>
        hne (lie_eq_zero_of_supportedOn_disjoint hdisj (hsupp 0) hIH.1)
      rw [Finset.not_disjoint_iff] at hnot_disj
      rcases hnot_disj with ⟨z, hz0, hz'⟩
      have hsum_eq : ∑ s : Fin (q + 2), rads s = rads 0 + ∑ s : Fin (q + 1), rads' s :=
        Fin.sum_univ_succ rads
      have hball0_diam : ∀ x ∈ ball n (sites 0) (rads 0), ∀ y ∈ ball n (sites 0) (rads 0),
          Nat.dist x y ≤ 2 * rads 0 := fun x hx y hy => by
        have hx' := (mem_ball.mp hx).2
        have hy' := (mem_ball.mp hy).2
        have htri := Nat.dist.triangle_inequality x (sites 0) y
        rw [Nat.dist_comm x (sites 0)] at htri
        omega
      intro x hx y hy
      rw [hU_eq, Finset.mem_union] at hx hy
      rw [hsum_eq]
      rcases hx with hx0 | hx' <;> rcases hy with hy0 | hy'
      · exact (hball0_diam x hx0 y hy0).trans (by omega)
      · have h1 := hball0_diam x hx0 z hz0
        have h2 := hdiam' z hz' y hy'
        have htri := Nat.dist.triangle_inequality x z y
        omega
      · have h1 := hdiam' x hx' z hz'
        have h2 := hball0_diam z hz0 y hy0
        have htri := Nat.dist.triangle_inequality x z y
        omega
      · exact (hdiam' x hx' y hy').trans (by omega)

/-- Kept radius tuples `rads : Fin q → ℕ` with `2 * ∑ s, rads s ≤ R`. -/
def keptRads (q R : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q => Finset.range (R + 1)).filter
    fun rads => 2 * ∑ s : Fin q, rads s ≤ R

lemma mem_keptRads {q R : ℕ} {rads : Fin q → ℕ} :
    rads ∈ keptRads q R ↔ 2 * ∑ s : Fin q, rads s ≤ R := by
  unfold keptRads
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hle s
  have hs : rads s ≤ ∑ j : Fin q, rads j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  omega

/-- Kept `(sites, rads)` pairs satisfying `isConnectedDiam` and `2 * ∑ rads ≤ R`. -/
def keptPairs (n q R : ℕ) : Finset ((Fin q → ℕ) × (Fin q → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin q => Lattice n) ×ˢ keptRads q R).filter
    fun p => isConnectedDiam n q p.1 p.2

/-- Explicit site-grouped local truncation of the `q`-fold nested commutator for a site-and-radius
decomposition `f : Fin q → ℕ → ℕ → QubitOp n`. -/
def approxIterCommSite {n : ℕ} (q R : ℕ) (f : Fin q → ℕ → ℕ → QubitOp n) (a : ℕ) : QubitOp n :=
  ∑ p ∈ (keptPairs n q R).filter (fun p => minBallUnion n q p.1 p.2 = a),
    rightIterComm q (fun s => f s (p.1 s) (p.2 s))

lemma supportedOn_approxIterCommSite {n q R a : ℕ} (hq : 1 ≤ q)
    {f : Fin q → ℕ → ℕ → QubitOp n}
    (hsupp : ∀ s, ∀ i ∈ Lattice n, ∀ r, SupportedOn n (ball n i r) (f s i r)) :
    SupportedOn n (intervalSupp n q R a) (approxIterCommSite q R f a) := by
  unfold approxIterCommSite
  refine supportedOn_sum (intervalSupp_subset_lattice n q R a) fun p hp => ?_
  rw [Finset.mem_filter] at hp
  rcases hp with ⟨hp_kept, hmin⟩
  unfold keptPairs at hp_kept
  rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp_kept
  rcases hp_kept with ⟨⟨hlat, hrads⟩, hconn⟩
  have hterm := (lie_iter_support_diam q hq p.1 p.2 (fun s => f s (p.1 s) (p.2 s)) hlat
    (fun s => hsupp s (p.1 s) (hlat s) (p.2 s))).1
  have hsub := ballUnion_subset_intervalSupp hq hlat hconn (mem_keptRads.mp hrads)
  rw [hmin] at hsub
  exact hterm.mono hsub (intervalSupp_subset_lattice n q R a)

lemma sum_approxIterCommSite_eq {n q R : ℕ} (hq : 1 ≤ q) (f : Fin q → ℕ → ℕ → QubitOp n) :
    ∑ a ∈ Lattice n, approxIterCommSite q R f a =
      ∑ p ∈ keptPairs n q R, rightIterComm q (fun s => f s (p.1 s) (p.2 s)) := by
  unfold approxIterCommSite
  refine Finset.sum_fiberwise_of_maps_to (s := keptPairs n q R) (t := Lattice n)
    (g := fun p => minBallUnion n q p.1 p.2) (fun p hp => ?_) _
  unfold keptPairs at hp
  rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
  exact minBallUnion_mem_lattice hq hp.1.1

/-- Continuity of `τs ↦ approxIterCommSite q R (fun s i r => f s i r τs) a` for continuous
time-dependent site-and-radius terms. -/
lemma continuous_approxIterCommSite {n q R a : ℕ} {α : Type*} [TopologicalSpace α]
    {f : Fin q → ℕ → ℕ → α → QubitOp n} (hf : ∀ s i r, Continuous (f s i r)) :
    Continuous (fun x : α => approxIterCommSite q R (fun s i r => f s i r x) a) := by
  unfold approxIterCommSite
  refine continuous_finset_sum_poly _ fun p _ => ?_
  have hgen : ∀ (m : ℕ) (g : Fin m → α → QubitOp n),
      (∀ s, Continuous (g s)) → Continuous (fun x => rightIterComm m (fun s => g s x)) := by
    intro m
    induction m with
    | zero => intro _ _; simpa [rightIterComm_zero] using continuous_const
    | succ m ih =>
      intro g hg
      cases m with
      | zero =>
        have hfun : (fun x => rightIterComm 1 (fun s => g s x)) = g 0 :=
          funext fun _ => rightIterComm_one _
        rw [hfun]; exact hg 0
      | succ m =>
        have hfun : (fun x => rightIterComm (m + 2) (fun s => g s x)) =
            fun x => g 0 x * rightIterComm (m + 1) (fun s => g s.succ x) -
              rightIterComm (m + 1) (fun s => g s.succ x) * g 0 x :=
          funext fun _ => by rw [rightIterComm_succ_succ, Ring.lie_def]
        rw [hfun]
        have hr := ih (fun s => g s.succ) (fun s => hg s.succ)
        exact ((hg 0).mul hr).sub (hr.mul (hg 0))
  exact hgen q (fun s => f s (p.1 s) (p.2 s)) fun s => hf s (p.1 s) (p.2 s)

end SiteDecompositionAndGeometry

section CombinatorialAndSummabilityHelpers

private lemma norm_lie_le' {n : ℕ} (A B : QubitOp n) : ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [Ring.lie_def]
  calc ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- Permutation ordering of `Fin (m + 1)` produced by expanding `rightIterComm (m + 1)` according
to `b : Fin m → Bool`. -/
private def ordOfBool : (m : ℕ) → (Fin m → Bool) → Equiv.Perm (Fin (m + 1))
  | 0, _ => Equiv.refl _
  | m + 1, b =>
    let e := ordOfBool m (fun i => b i.succ)
    if b 0 then
      { toFun := Fin.lastCases 0 (fun i => (e i).succ)
        invFun := Fin.cases (Fin.last (m + 1)) (fun j => (e.symm j).castSucc)
        left_inv := fun k => by refine Fin.lastCases (by simp) (fun i => by simp) k
        right_inv := fun k => by refine Fin.cases (by simp) (fun j => by simp) k }
    else
      { toFun := Fin.cases 0 (fun i => (e i).succ)
        invFun := Fin.cases 0 (fun j => (e.symm j).succ)
        left_inv := fun k => by refine Fin.cases (by simp) (fun i => by simp) k
        right_inv := fun k => by refine Fin.cases (by simp) (fun j => by simp) k }

/-- Sign `±1` associated with `b : Fin m → Bool` in the expansion of `rightIterComm (m + 1)`. -/
private def signOfBool : (m : ℕ) → (Fin m → Bool) → ℝ
  | 0, _ => 1
  | m + 1, b => (if b 0 then -1 else 1) * signOfBool m (fun i => b i.succ)

private lemma abs_signOfBool : ∀ {m : ℕ} (b : Fin m → Bool), |signOfBool m b| = 1
  | 0, _ => by simp [signOfBool]
  | m + 1, b => by
    simp only [signOfBool, abs_mul, abs_signOfBool (fun i => b i.succ), mul_one]
    cases b 0 <;> norm_num

private lemma rightIterComm_eq_sum_signed_prods {n : ℕ} :
    ∀ (m : ℕ) (X : Fin (m + 1) → QubitOp n),
      rightIterComm (m + 1) X =
        ∑ b : Fin m → Bool,
          signOfBool m b • (List.ofFn fun j : Fin (m + 1) => X (ordOfBool m b j)).prod := by
  intro m
  induction m with
  | zero =>
    intro X
    rw [rightIterComm_one, Finset.univ_unique]
    simp [signOfBool, ordOfBool, List.ofFn_succ]
  | succ m ih =>
    intro X
    rw [rightIterComm_succ_succ, Ring.lie_def, ih (fun i => X i.succ)]
    let eSplit : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
        invFun := fun b => (b 0, fun i => b i.succ)
        left_inv := fun ⟨_, _⟩ => by ext <;> simp
        right_inv := fun b => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i }
    rw [← Equiv.sum_comp eSplit (fun b =>
      signOfBool (m + 1) b • (List.ofFn fun j : Fin (m + 2) => X (ordOfBool (m + 1) b j)).prod),
      Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg, add_comm]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have htrue : (eSplit (true, b')) 0 = true := rfl
      have htail : (fun i : Fin m => (eSplit (true, b')) i.succ) = b' := rfl
      have hsign : signOfBool (m + 1) (eSplit (true, b')) = -signOfBool m b' := by
        simp [signOfBool, htrue, htail]
      have hprod : (List.ofFn fun j : Fin (m + 2) =>
          X (ordOfBool (m + 1) (eSplit (true, b')) j)).prod =
          (List.ofFn fun j : Fin (m + 1) => X (ordOfBool m b' j).succ).prod * X 0 := by
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        congr 1
        · refine congrArg List.prod (List.ext_getElem (by simp) fun i _ _ => ?_)
          simp [ordOfBool, htrue, htail]
        · simp [ordOfBool, htrue]
      rw [hsign, hprod, neg_smul, smul_mul_assoc]
    · refine Finset.sum_congr rfl fun b' _ => ?_
      have hfalse : (eSplit (false, b')) 0 = false := rfl
      have htail : (fun i : Fin m => (eSplit (false, b')) i.succ) = b' := rfl
      have hsign : signOfBool (m + 1) (eSplit (false, b')) = signOfBool m b' := by
        simp [signOfBool, hfalse, htail]
      have hprod : (List.ofFn fun j : Fin (m + 2) =>
          X (ordOfBool (m + 1) (eSplit (false, b')) j)).prod =
          X 0 * (List.ofFn fun j : Fin (m + 1) => X (ordOfBool m b' j).succ).prod := by
        rw [List.ofFn_succ, List.prod_cons]; rfl
      rw [hsign, hprod, mul_smul_comm]

private lemma norm_rightIterComm_le {n : ℕ} :
    ∀ {q : ℕ}, 1 ≤ q → ∀ X : Fin q → QubitOp n,
      ‖rightIterComm q X‖ ≤ (2 : ℝ) ^ (q - 1) * ∏ s : Fin q, ‖X s‖ := by
  intro q hq
  induction q with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero => intro X; simp [rightIterComm_one]
    | succ q =>
      intro X
      rw [rightIterComm_succ_succ, Fin.prod_univ_succ]
      have h1 := norm_lie_le' (X 0) (rightIterComm (q + 1) fun i => X i.succ)
      have h2 := ih (Nat.succ_pos q) (fun i => X i.succ)
      calc ‖⁅X 0, rightIterComm (q + 1) fun i => X i.succ⁆‖
          ≤ 2 * ‖X 0‖ * ‖rightIterComm (q + 1) fun i => X i.succ‖ := h1
        _ ≤ 2 * ‖X 0‖ * ((2 : ℝ) ^ q * ∏ s : Fin (q + 1), ‖X s.succ‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 : ℝ) ^ (q + 1) * (‖X 0‖ * ∏ s : Fin (q + 1), ‖X s.succ‖) := by
            rw [pow_succ']; ring

/-- Elementary polynomial-vs-exponential absorption inequality (with zero factorials):
`(4 S + 1)^(q - 1) * exp (-S / (2 κ)) ≤ (16 κ q + 1)^(q - 1) * exp (-S / (4 κ))`. -/
private lemma poly_mul_exp_le {q : ℕ} (hq : 1 ≤ q) {κ S : ℝ} (hκ : 0 < κ) (hS : 0 ≤ S) :
    (4 * S + 1) ^ (q - 1) * Real.exp (-S / (2 * κ)) ≤
      (16 * κ * (q : ℝ) + 1) ^ (q - 1) * Real.exp (-S / (4 * κ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let α : ℝ := 4 * κ * (q : ℝ)
  have hα : 0 < α := by dsimp only [α]; positivity
  have hlin : 4 * S + 1 ≤ (16 * κ * (q : ℝ) + 1) * Real.exp (S / α) := by
    have h1 : 4 * S + 1 ≤ (4 * α + 1) * (1 + S / α) := by
      have hprod : (4 * α + 1) * (1 + S / α) = 4 * α + 1 + 4 * S + S / α := by
        field_simp [hα.ne']; ring
      have hnn : 0 ≤ S / α := div_nonneg hS hα.le
      linarith
    have h2 : 1 + S / α ≤ Real.exp (S / α) := by linarith [Real.add_one_le_exp (S / α)]
    have h4α : 4 * α + 1 = 16 * κ * (q : ℝ) + 1 := by dsimp only [α]; ring
    calc 4 * S + 1
        ≤ (4 * α + 1) * (1 + S / α) := h1
      _ ≤ (4 * α + 1) * Real.exp (S / α) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (16 * κ * (q : ℝ) + 1) * Real.exp (S / α) := by rw [h4α]
  have hpow : (4 * S + 1) ^ (q - 1) ≤
      (16 * κ * (q : ℝ) + 1) ^ (q - 1) * Real.exp (((q - 1 : ℕ) : ℝ) * (S / α)) := by
    calc (4 * S + 1) ^ (q - 1)
        ≤ ((16 * κ * (q : ℝ) + 1) * Real.exp (S / α)) ^ (q - 1) :=
          pow_le_pow_left₀ (by linarith) hlin (q - 1)
      _ = (16 * κ * (q : ℝ) + 1) ^ (q - 1) * (Real.exp (S / α)) ^ (q - 1) := mul_pow _ _ _
      _ = (16 * κ * (q : ℝ) + 1) ^ (q - 1) * Real.exp (((q - 1 : ℕ) : ℝ) * (S / α)) := by
          rw [← Real.exp_nat_mul]
  have hexp : Real.exp (((q - 1 : ℕ) : ℝ) * (S / α)) * Real.exp (-S / (2 * κ)) ≤
      Real.exp (-S / (4 * κ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    have hmul : ((q - 1 : ℕ) : ℝ) * (S / α) ≤ (q : ℝ) * (S / α) :=
      mul_le_mul_of_nonneg_right hq1 (div_nonneg hS hα.le)
    have hsimp : (q : ℝ) * (S / α) + -S / (2 * κ) = -S / (4 * κ) := by
      dsimp only [α]; field_simp [hκ.ne', hq_pos.ne']; ring
    linarith
  calc (4 * S + 1) ^ (q - 1) * Real.exp (-S / (2 * κ))
      ≤ ((16 * κ * (q : ℝ) + 1) ^ (q - 1) * Real.exp (((q - 1 : ℕ) : ℝ) * (S / α))) *
          Real.exp (-S / (2 * κ)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (16 * κ * (q : ℝ) + 1) ^ (q - 1) *
          (Real.exp (((q - 1 : ℕ) : ℝ) * (S / α)) * Real.exp (-S / (2 * κ))) := by ring
    _ ≤ (16 * κ * (q : ℝ) + 1) ^ (q - 1) * Real.exp (-S / (4 * κ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Cardinality of `(Fin q → ℕ)` functions anchored at `sites t = l` with all other coordinates in
a ball `B` of cardinality at most `M`. -/
private lemma card_anchored_sites_le {n q : ℕ} (t : Fin q) (l : ℕ) (B : Finset ℕ) :
    ((Fintype.piFinset fun _ : Fin q => Lattice n).filter
      (fun sites => sites t = l ∧ ∀ s : Fin q, sites s ∈ B)).card ≤ B.card ^ (q - 1) := by
  let Sset := (Fintype.piFinset fun _ : Fin q => Lattice n).filter
    (fun sites => sites t = l ∧ ∀ s : Fin q, sites s ∈ B)
  let Tset : Finset (Fin (q - 1) → ℕ) := Fintype.piFinset fun _ : Fin (q - 1) => B
  let e : Fin (q - 1) ≃ {s : Fin q // s ≠ t} := by
    have hcard : Fintype.card {s : Fin q // s ≠ t} = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact (Fintype.equivFinOfCardEq hcard).symm
  let φ : (Fin q → ℕ) → (Fin (q - 1) → ℕ) := fun sites j => sites (e j).1
  have hmaps : ∀ sites ∈ Sset, φ sites ∈ Tset := by
    intro sites hsites
    rw [Finset.mem_filter] at hsites
    rw [Fintype.mem_piFinset]
    intro j; exact hsites.2.2 (e j).1
  have hinj : Set.InjOn φ Sset := by
    intro s₁ h₁ s₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    funext s
    by_cases hst : s = t
    · rw [hst, h₁.2.1, h₂.2.1]
    · have hval := congrFun heq (e.symm ⟨s, hst⟩)
      dsimp only [φ] at hval
      simpa using hval
  calc Sset.card
      ≤ Tset.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = B.card ^ (q - 1) := by simp [Tset]

/-- Number of connected site tuples `sites : Fin q → Lattice n` touching a fixed site `l` for
fixed radii `rads`. -/
private lemma card_connected_sites_touching_le {n q : ℕ} (l : ℕ) (rads : Fin q → ℕ) :
    ((Fintype.piFinset fun _ : Fin q => Lattice n).filter
      (fun sites => isConnectedDiam n q sites rads ∧ l ∈ Finset.univ.image sites)).card ≤
      q * (4 * (∑ s : Fin q, rads s) + 1) ^ (q - 1) := by
  let Rsum : ℕ := 2 * ∑ s : Fin q, rads s
  let B : Finset ℕ := ball n l Rsum
  have hB_card : B.card ≤ 4 * (∑ s : Fin q, rads s) + 1 := by
    have h := card_ball_le n l Rsum
    dsimp only [B, Rsum] at h ⊢; omega
  have hsub : (Fintype.piFinset fun _ : Fin q => Lattice n).filter
      (fun sites => isConnectedDiam n q sites rads ∧ l ∈ Finset.univ.image sites) ⊆
      Finset.univ.biUnion fun t : Fin q =>
        (Fintype.piFinset fun _ : Fin q => Lattice n).filter
          (fun sites => sites t = l ∧ ∀ s : Fin q, sites s ∈ B) := by
    intro sites hsites
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hsites
    rcases hsites with ⟨hlat, hconn, hl⟩
    rcases Finset.mem_image.mp hl with ⟨t, _, ht⟩
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hlat, ht, fun s => ?_⟩⟩
    have hts := hconn (sites t) (site_mem_ballUnion t (hlat t))
      (sites s) (site_mem_ballUnion s (hlat s))
    rw [ht] at hts
    exact mem_ball.mpr ⟨Finset.mem_range.mp (hlat s), hts⟩
  calc ((Fintype.piFinset fun _ : Fin q => Lattice n).filter
          (fun sites => isConnectedDiam n q sites rads ∧ l ∈ Finset.univ.image sites)).card
      ≤ (Finset.univ.biUnion fun t : Fin q =>
          (Fintype.piFinset fun _ : Fin q => Lattice n).filter
            (fun sites => sites t = l ∧ ∀ s : Fin q, sites s ∈ B)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t : Fin q, ((Fintype.piFinset fun _ : Fin q => Lattice n).filter
          (fun sites => sites t = l ∧ ∀ s : Fin q, sites s ∈ B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin q, B.card ^ (q - 1) :=
        Finset.sum_le_sum fun t _ => card_anchored_sites_le t l B
    _ = q * B.card ^ (q - 1) := by simp
    _ ≤ q * (4 * (∑ s : Fin q, rads s) + 1) ^ (q - 1) :=
        Nat.mul_le_mul_left q (Nat.pow_le_pow_left hB_card (q - 1))

/-- Total number of connected site tuples `sites : Fin q → Lattice n` for fixed radii `rads`. -/
private lemma card_connected_sites_le {n q : ℕ} (hq : 1 ≤ q) (rads : Fin q → ℕ) :
    ((Fintype.piFinset fun _ : Fin q => Lattice n).filter
      (fun sites => isConnectedDiam n q sites rads)).card ≤
      n * (4 * (∑ s : Fin q, rads s) + 1) ^ (q - 1) := by
  let Rsum : ℕ := 2 * ∑ s : Fin q, rads s
  let s0 : Fin q := ⟨0, hq⟩
  have hsub : (Fintype.piFinset fun _ : Fin q => Lattice n).filter
      (fun sites => isConnectedDiam n q sites rads) ⊆
      (Lattice n).biUnion fun l =>
        (Fintype.piFinset fun _ : Fin q => Lattice n).filter
          (fun sites => sites s0 = l ∧ ∀ s : Fin q, sites s ∈ ball n l Rsum) := by
    intro sites hsites
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hsites
    rcases hsites with ⟨hlat, hconn⟩
    refine Finset.mem_biUnion.mpr ⟨sites s0, hlat s0,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hlat, rfl, fun s => ?_⟩⟩
    have hdist := hconn (sites s0) (site_mem_ballUnion s0 (hlat s0))
      (sites s) (site_mem_ballUnion s (hlat s))
    exact mem_ball.mpr ⟨Finset.mem_range.mp (hlat s), hdist⟩
  calc ((Fintype.piFinset fun _ : Fin q => Lattice n).filter
          (fun sites => isConnectedDiam n q sites rads)).card
      ≤ ((Lattice n).biUnion fun l =>
          (Fintype.piFinset fun _ : Fin q => Lattice n).filter
            (fun sites => sites s0 = l ∧ ∀ s : Fin q, sites s ∈ ball n l Rsum)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ l ∈ Lattice n, ((Fintype.piFinset fun _ : Fin q => Lattice n).filter
          (fun sites => sites s0 = l ∧ ∀ s : Fin q, sites s ∈ ball n l Rsum)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ l ∈ Lattice n, (ball n l Rsum).card ^ (q - 1) :=
        Finset.sum_le_sum fun l _ => card_anchored_sites_le s0 l (ball n l Rsum)
    _ ≤ ∑ _l ∈ Lattice n, (4 * (∑ s : Fin q, rads s) + 1) ^ (q - 1) := by
        refine Finset.sum_le_sum fun l _ => Nat.pow_le_pow_left ?_ (q - 1)
        have h := card_ball_le n l Rsum; dsimp only [Rsum] at h ⊢; omega
    _ = n * (4 * (∑ s : Fin q, rads s) + 1) ^ (q - 1) := by
        rw [Finset.sum_const, card_lattice, smul_eq_mul]

/-- Product-exponential summability and explicit bound on `Fin q → ℕ`. -/
private lemma summable_prod_exp_neg_div (q : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun rads : Fin q → ℕ => Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)) ∧
      (∑' rads : Fin q → ℕ, Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)) ≤ (1 + κ) ^ q := by
  induction q with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp [tsum_fintype]
  | succ q ih =>
    let e : (ℕ × (Fin q → ℕ)) ≃ (Fin (q + 1) → ℕ) :=
      { toFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
        invFun := fun r => (r 0, fun i => r i.succ)
        left_inv := fun ⟨_, _⟩ => by ext <;> simp
        right_inv := fun r => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i }
    have hcomp : (fun p : ℕ × (Fin q → ℕ) =>
          Real.exp (-(∑ s : Fin (q + 1), ((e p s : ℕ) : ℝ)) / κ)) =
        fun p => Real.exp (-(p.1 : ℝ) / κ) *
          Real.exp (-(∑ s : Fin q, (p.2 s : ℝ)) / κ) := by
      funext ⟨r0, r'⟩
      rw [Fin.sum_univ_succ, ← Real.exp_add]
      congr 1; simp [e]; ring
    have hprod_sum : Summable (fun p : ℕ × (Fin q → ℕ) =>
        Real.exp (-(p.1 : ℝ) / κ) * Real.exp (-(∑ s : Fin q, (p.2 s : ℝ)) / κ)) :=
      (summable_exp_neg_div hκ).mul_of_nonneg ih.1 (fun _ => (Real.exp_pos _).le)
        (fun _ => (Real.exp_pos _).le)
    have hsum : Summable (fun rads : Fin (q + 1) → ℕ =>
        Real.exp (-(∑ s : Fin (q + 1), (rads s : ℝ)) / κ)) := by
      rw [← e.summable_iff]
      change Summable (fun p : ℕ × (Fin q → ℕ) =>
        Real.exp (-(∑ s : Fin (q + 1), ((e p s : ℕ) : ℝ)) / κ))
      rw [hcomp]; exact hprod_sum
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq, hcomp, hprod_sum.tsum_prod' (fun b => by
      simpa using ih.1.mul_left (Real.exp (-(b : ℝ) / κ)))]
    simp_rw [tsum_mul_left, tsum_mul_right]
    rw [pow_succ']
    exact mul_le_mul (tsum_exp_neg_div_le hκ) ih.2
      (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)

/-- Distributing a `q`-fold nested commutator over `q` absolutely summable series. -/
private lemma hasSum_rightIterComm_rads {n : ℕ} :
    ∀ {q : ℕ}, 1 ≤ q → ∀ X : Fin q → ℕ → QubitOp n,
      (∀ s, Summable (fun r : ℕ => ‖X s r‖)) →
      Summable (fun rads : Fin q → ℕ => ‖rightIterComm q (fun s => X s (rads s))‖) ∧
      ∑' rads : Fin q → ℕ, rightIterComm q (fun s => X s (rads s)) =
        rightIterComm q (fun s => ∑' r : ℕ, X s r) := by
  intro q hq
  induction q with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero =>
      intro X hX
      let e : ℕ ≃ (Fin 1 → ℕ) :=
        { toFun := fun r _ => r
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
      have h1 : Summable (fun rads : Fin 1 → ℕ => ‖rightIterComm 1 (fun s => X s (rads s))‖) := by
        rw [← e.summable_iff]
        have hEq : ((fun rads : Fin 1 → ℕ => ‖rightIterComm 1 (fun s => X s (rads s))‖) ∘ e) =
            fun r => ‖X 0 r‖ := funext fun _ => by simp [e, rightIterComm_one]
        rw [hEq]; exact hX 0
      refine ⟨h1, ?_⟩
      rw [← e.tsum_eq]
      simp [e, rightIterComm_one]
    | succ q =>
      intro X hX
      have hIH := ih (Nat.succ_pos q) (fun s => X s.succ) (fun s => hX s.succ)
      let e : (ℕ × (Fin (q + 1) → ℕ)) ≃ (Fin (q + 2) → ℕ) :=
        { toFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
          invFun := fun r => (r 0, fun i => r i.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> simp
          right_inv := fun r => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i }
      have hnorm_prod : Summable (fun p : ℕ × (Fin (q + 1) → ℕ) =>
          ‖⁅X 0 p.1, rightIterComm (q + 1) (fun s => X s.succ (p.2 s))⁆‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun p => norm_lie_le' _ _) ?_
        have hmul := (hX 0).mul_of_nonneg hIH.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have h2 := hmul.mul_left (2 : ℝ)
        simpa [mul_assoc] using h2
      have hnorm_sum : Summable (fun rads : Fin (q + 2) → ℕ =>
          ‖rightIterComm (q + 2) (fun s => X s (rads s))‖) := by
        rw [← e.summable_iff]
        have hEq : ((fun rads : Fin (q + 2) → ℕ =>
              ‖rightIterComm (q + 2) (fun s => X s (rads s))‖) ∘ e) =
            fun p => ‖⁅X 0 p.1, rightIterComm (q + 1) (fun s => X s.succ (p.2 s))⁆‖ :=
          funext fun ⟨_, _⟩ => by simp [e, rightIterComm_succ_succ]
        rw [hEq]; exact hnorm_prod
      refine ⟨hnorm_sum, ?_⟩
      rw [← e.tsum_eq]
      have hcomp_eq : (fun p : ℕ × (Fin (q + 1) → ℕ) =>
            rightIterComm (q + 2) (fun s => X s (e p s))) =
          fun p => ⁅X 0 p.1, rightIterComm (q + 1) (fun s => X s.succ (p.2 s))⁆ := by
        funext ⟨_, _⟩; simp [e, rightIterComm_succ_succ]
      have hrow : ∀ r0 : ℕ, Summable (fun r' : Fin (q + 1) → ℕ =>
          ⁅X 0 r0, rightIterComm (q + 1) (fun s => X s.succ (r' s))⁆) := fun r0 => by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun r' => norm_lie_le' _ _) ?_)
        have hmul := hIH.1.mul_left (2 * ‖X 0 r0‖)
        simpa [mul_assoc] using hmul
      rw [hcomp_eq, hnorm_prod.of_norm.tsum_prod' hrow]
      have hinner : ∀ r0 : ℕ,
          (∑' r' : Fin (q + 1) → ℕ,
            ⁅X 0 r0, rightIterComm (q + 1) (fun s => X s.succ (r' s))⁆) =
          ⁅X 0 r0, rightIterComm (q + 1) (fun s => ∑' r : ℕ, X s.succ r)⁆ := by
        intro r0
        let adL : QubitOp n →L[ℝ] QubitOp n :=
          ContinuousLinearMap.mul ℝ (QubitOp n) (X 0 r0) -
            (ContinuousLinearMap.mul ℝ (QubitOp n)).flip (X 0 r0)
        have hmap := adL.map_tsum hIH.1.of_norm
        have hEq : (fun r' : Fin (q + 1) → ℕ =>
              ⁅X 0 r0, rightIterComm (q + 1) (fun s => X s.succ (r' s))⁆) =
            fun r' => adL (rightIterComm (q + 1) (fun s => X s.succ (r' s))) := by
          funext r'; simp [adL, Ring.lie_def]
        rw [hEq, ← hmap, hIH.2]
        simp [adL, Ring.lie_def]
      simp_rw [hinner]
      let adR : QubitOp n →L[ℝ] QubitOp n :=
        (ContinuousLinearMap.mul ℝ (QubitOp n)).flip
          (rightIterComm (q + 1) (fun s => ∑' r : ℕ, X s.succ r)) -
          ContinuousLinearMap.mul ℝ (QubitOp n)
            (rightIterComm (q + 1) (fun s => ∑' r : ℕ, X s.succ r))
      have hmapR := adR.map_tsum (hX 0).of_norm
      have hEqR : (fun r0 : ℕ =>
            ⁅X 0 r0, rightIterComm (q + 1) (fun s => ∑' r : ℕ, X s.succ r)⁆) =
          fun r0 => adR (X 0 r0) := by
        funext r0; simp [adR, Ring.lie_def]
      rw [hEqR, ← hmapR, rightIterComm_succ_succ]
      simp [adR, Ring.lie_def]

end CombinatorialAndSummabilityHelpers

section MainCommutatorLemma

/-- Explicit site-decomposition engine for `lem:commutators-between-1-local-Ham`:
given a `q`-tuple (`q ≥ 1`) of site-and-radius decompositions `f s i r` with `0 ≤ c`, `0 < κ`,
the finite site-grouped truncation `V = ∑ a ∈ Lattice n, approxIterCommSite q R f a` satisfies:
1. `V ∈ H(c_q, 2^q κ, q, 1)` with `c_q` depending ONLY on `(c, κ, q)` (independent of `n, R`),
2. each `approxIterCommSite q R f a` is supported on `intervalSupp n q R a` (`card ≤ q + R`),
3. `‖V - rightIterComm q H‖ ≤ C(c, κ, q) * n * exp (-R / (4 κ))`. -/
theorem approx_iterated_lie_of_site_decomp {n q R : ℕ} {c κ : ℝ}
    (hq : 1 ≤ q) (hc : 0 ≤ c) (hκ : 0 < κ)
    (f : Fin q → ℕ → ℕ → QubitOp n)
    (hf : ∀ s, ∀ i ∈ Lattice n, ∀ r : ℕ,
      SupportedOn n (ball n i r) (f s i r) ∧ ‖f s i r‖ ≤ c * Real.exp (-(r : ℝ) / κ)) :
    let H : Fin q → QubitOp n := fun s => ∑ i ∈ Lattice n, ∑' r : ℕ, f s i r
    let D : ℝ := (2 : ℝ) ^ (q - 1) * (q : ℝ) * (16 * κ * (q : ℝ) + 1) ^ (q - 1) *
      (1 + 4 * κ) ^ q
    let V : QubitOp n := ∑ a ∈ Lattice n, approxIterCommSite q R f a
    IsConcentratedHam n (c * D ^ ((1 : ℝ) / (q : ℝ))) (2 ^ q * κ) q 1 V ∧
    (∀ a ∈ Lattice n, SupportedOn n (intervalSupp n q R a) (approxIterCommSite q R f a)) ∧
    ‖V - rightIterComm q H‖ ≤
      (2 : ℝ) ^ (q - 1) * c ^ q * (16 * κ * (q : ℝ) + 1) ^ (q - 1) * (1 + 4 * κ) ^ q *
        (n : ℝ) * Real.exp (-(R : ℝ) / (4 * κ)) := by
  classical
  dsimp only
  set H : Fin q → QubitOp n := fun s => ∑ i ∈ Lattice n, ∑' r : ℕ, f s i r
  set D : ℝ := (2 : ℝ) ^ (q - 1) * (q : ℝ) * (16 * κ * (q : ℝ) + 1) ^ (q - 1) *
    (1 + 4 * κ) ^ q
  set V : QubitOp n := ∑ a ∈ Lattice n, approxIterCommSite q R f a
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have h2q_ge : (2 : ℝ) * κ ≤ (2 : ℝ) ^ q * κ := by
    have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
    simp only [pow_one] at hpow
    exact mul_le_mul_of_nonneg_right hpow hκ.le
  -- Part 2: Support of each site term
  have hV_supp : ∀ a ∈ Lattice n,
      SupportedOn n (intervalSupp n q R a) (approxIterCommSite q R f a) := fun a _ =>
    supportedOn_approxIterCommSite hq fun s i hi r => (hf s i hi r).1
  -- Part 1: Concentrated Hamiltonian membership of V
  have hV_conc : IsConcentratedHam n (c * D ^ ((1 : ℝ) / (q : ℝ))) (2 ^ q * κ) q 1 V := by
    have hV_eq : V = ∑ p ∈ keptPairs n q R, rightIterComm q (fun s => f s (p.1 s) (p.2 s)) :=
      sum_approxIterCommSite_eq hq f
    have hunscaled : IsConcentratedHam n c (2 ^ q * κ) q D V := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      let Idx := {p : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ) // p ∈ keptPairs n (m + 1) R} ×
        (Fin m → Bool)
      let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
      let coeff : Idx → ℝ := fun x =>
        signOfBool m x.2 * Real.exp (-(∑ s : Fin (m + 1), (x.1.1.2 s : ℝ)) / (2 * κ))
      let supp : Idx → Finset ℕ := fun x => Finset.univ.image x.1.1.1
      let factor : ((Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ)) → Fin (m + 1) → QubitOp n :=
        fun p s => Real.exp ((p.2 s : ℝ) / (2 * κ)) • f s (p.1 s) (p.2 s)
      let term : Idx → QubitOp n := fun x =>
        (List.ofFn fun j : Fin (m + 1) => factor x.1.1 (ordOfBool m x.2 j)).prod
      refine isConcentratedHam_iff.mpr ⟨Fintype.card Idx, fun i => coeff (eIdx i),
        fun i => supp (eIdx i), fun i => term (eIdx i), ?_, fun i => ?_, fun l hl => ?_⟩
      · have hcomp : (∑ i : Fin (Fintype.card Idx), coeff (eIdx i) • term (eIdx i)) =
            ∑ x : Idx, coeff x • term x :=
          Equiv.sum_comp eIdx (fun x : Idx => coeff x • term x)
        dsimp only
        rw [hcomp, hV_eq, Fintype.sum_prod_type]
        rw [← Finset.sum_attach (keptPairs n (m + 1) R)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [rightIterComm_eq_sum_signed_prods m]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [coeff, term]
        have hpull : (List.ofFn fun j : Fin (m + 1) =>
              f (ordOfBool m b j) (p.1.1 (ordOfBool m b j)) (p.1.2 (ordOfBool m b j))).prod =
            Real.exp (-(∑ s : Fin (m + 1), (p.1.2 s : ℝ)) / (2 * κ)) •
              (List.ofFn fun j : Fin (m + 1) => factor p.1 (ordOfBool m b j)).prod := by
          have hscale : ∀ {r : ℕ} (sc : Fin r → ℝ) (fs : Fin r → QubitOp n),
              (List.ofFn fun j : Fin r => sc j • fs j).prod =
                (∏ j : Fin r, sc j) • (List.ofFn fs).prod := by
            intro r
            induction r with
            | zero => intro _ _; simp
            | succ r ihr =>
              intro sc fs
              rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
                Fin.prod_univ_succ, smul_mul_assoc, ihr (fun j => sc j.succ) (fun j => fs j.succ),
                mul_smul_comm, smul_smul]
          have hstep := hscale
            (fun j : Fin (m + 1) => Real.exp ((p.1.2 (ordOfBool m b j) : ℝ) / (2 * κ)))
            (fun j : Fin (m + 1) => f (ordOfBool m b j) (p.1.1 (ordOfBool m b j))
              (p.1.2 (ordOfBool m b j)))
          dsimp only [factor]
          rw [hstep, smul_smul]
          have hprod_exp : (∏ j : Fin (m + 1),
                Real.exp ((p.1.2 (ordOfBool m b j) : ℝ) / (2 * κ))) =
              Real.exp ((∑ s : Fin (m + 1), (p.1.2 s : ℝ)) / (2 * κ)) := by
            rw [← Real.exp_sum, ← Finset.sum_div,
              Equiv.sum_comp (ordOfBool m b) (fun s : Fin (m + 1) => (p.1.2 s : ℝ))]
          rw [hprod_exp, ← Real.exp_add]
          have hzero : -(∑ s : Fin (m + 1), (p.1.2 s : ℝ)) / (2 * κ) +
              (∑ s : Fin (m + 1), (p.1.2 s : ℝ)) / (2 * κ) = 0 := by ring
          rw [hzero, Real.exp_zero, one_smul]
        rw [hpull, smul_smul]
      · dsimp only
        rcases eIdx i with ⟨⟨p, hp⟩, b⟩
        dsimp only [supp, term]
        unfold keptPairs at hp
        rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
        have hlat := hp.1.1
        refine isConcentratedString_iff.mpr ⟨fun j => p.1 (ordOfBool m b j),
          fun j => factor p (ordOfBool m b j), fun j => hlat _, ?_, rfl, fun j => ?_⟩
        · ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨s, hs⟩ => ⟨(ordOfBool m b).symm s, by simpa using hs⟩,
            fun ⟨j, hj⟩ => ⟨ordOfBool m b j, hj⟩⟩
        · set s := ordOfBool m b j
          have hfs := hf s (p.1 s) (hlat s) (p.2 s)
          have hconc2 : IsConcentrated n (p.1 s) c (2 * κ) (factor p s) := by
            refine isConcentrated_iff.mpr ⟨fun r => if r = p.2 s then factor p s else 0,
              hasSum_ite_eq (p.2 s) (factor p s), fun r => ?_⟩
            by_cases hr : r = p.2 s
            · subst hr
              simp only [↓reduceIte, factor]
              refine ⟨hfs.1.smul_real _, ?_⟩
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              calc Real.exp ((p.2 s : ℝ) / (2 * κ)) * ‖f s (p.1 s) (p.2 s)‖
                  ≤ Real.exp ((p.2 s : ℝ) / (2 * κ)) * (c * Real.exp (-(p.2 s : ℝ) / κ)) :=
                    mul_le_mul_of_nonneg_left hfs.2 (Real.exp_pos _).le
                _ = c * Real.exp (-(p.2 s : ℝ) / (2 * κ)) := by
                    rw [mul_left_comm, ← Real.exp_add]
                    congr 2; field_simp [hκ.ne']; ring
            · simp only [hr, ↓reduceIte]
              exact ⟨supportedOn_zero (ball_subset_lattice n (p.1 s) r), by
                rw [norm_zero]; positivity⟩
          exact hconc2.mono hc le_rfl (by positivity) h2q_ge
      · rw [Finset.sum_filter]
        have hcomp : (∑ i : Fin (Fintype.card Idx),
              if l ∈ supp (eIdx i) then |coeff (eIdx i)| else 0) =
            ∑ x : Idx, if l ∈ supp x then |coeff x| else 0 :=
          Equiv.sum_comp eIdx (fun x : Idx => if l ∈ supp x then |coeff x| else 0)
        dsimp only
        rw [hcomp, Fintype.sum_prod_type]
        have hinner_b : ∀ p : {p // p ∈ keptPairs n (m + 1) R},
            (∑ b : Fin m → Bool, if l ∈ supp (p, b) then |coeff (p, b)| else 0) =
              (2 : ℝ) ^ m *
                (if l ∈ Finset.univ.image p.1.1 then
                  Real.exp (-(∑ s : Fin (m + 1), (p.1.2 s : ℝ)) / (2 * κ))
                else 0) := by
          intro p
          have hconst : ∀ b : Fin m → Bool,
              (if l ∈ supp (p, b) then |coeff (p, b)| else 0) =
                (if l ∈ Finset.univ.image p.1.1 then
                  Real.exp (-(∑ s : Fin (m + 1), (p.1.2 s : ℝ)) / (2 * κ))
                else 0) := fun b => by
            dsimp only [supp, coeff]
            rw [abs_mul, abs_signOfBool b, one_mul, abs_of_pos (Real.exp_pos _)]
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        simp_rw [hinner_b]
        rw [← Finset.mul_sum, Finset.univ_eq_attach,
          Finset.sum_attach (keptPairs n (m + 1) R) (fun p =>
            if l ∈ Finset.univ.image p.1 then
              Real.exp (-(∑ s : Fin (m + 1), (p.2 s : ℝ)) / (2 * κ))
            else 0)]
        have hgroup : (∑ p ∈ keptPairs n (m + 1) R,
              if l ∈ Finset.univ.image p.1 then
                Real.exp (-(∑ s : Fin (m + 1), (p.2 s : ℝ)) / (2 * κ))
              else 0) ≤
            ∑ rads ∈ keptRads (m + 1) R,
              (((m + 1 : ℕ) : ℝ) * (4 * (∑ s : Fin (m + 1), (rads s : ℝ)) + 1) ^ m) *
                Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (2 * κ)) := by
          unfold keptPairs
          rw [Finset.sum_filter, Finset.sum_product_right]
          refine Finset.sum_le_sum fun rads _ => ?_
          have hrew : (∑ sites ∈ Fintype.piFinset fun _ : Fin (m + 1) => Lattice n,
                if isConnectedDiam n (m + 1) sites rads then
                  if l ∈ Finset.univ.image sites then
                    Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (2 * κ))
                  else 0
                else 0) =
              (((Fintype.piFinset fun _ : Fin (m + 1) => Lattice n).filter
                (fun sites => isConnectedDiam n (m + 1) sites rads ∧
                  l ∈ Finset.univ.image sites)).card : ℝ) *
                Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (2 * κ)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
            refine Finset.sum_congr rfl fun sites _ => by
              by_cases h1 : isConnectedDiam n (m + 1) sites rads <;>
                by_cases h2 : l ∈ Finset.univ.image sites <;> simp [h1, h2]
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hcard : (((Fintype.piFinset fun _ : Fin (m + 1) => Lattice n).filter
                (fun sites => isConnectedDiam n (m + 1) sites rads ∧
                  l ∈ Finset.univ.image sites)).card : ℝ) ≤
              (((m + 1) * (4 * (∑ s : Fin (m + 1), rads s) + 1) ^ m : ℕ) : ℝ) := by
            exact_mod_cast card_connected_sites_touching_le l rads
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum,
            Nat.cast_one] using hcard
        have habsorb : (∑ rads ∈ keptRads (m + 1) R,
              (((m + 1 : ℕ) : ℝ) * (4 * (∑ s : Fin (m + 1), (rads s : ℝ)) + 1) ^ m) *
                Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (2 * κ))) ≤
            ((m + 1 : ℕ) : ℝ) * (16 * κ * ((m + 1 : ℕ) : ℝ) + 1) ^ m * (1 + 4 * κ) ^ (m + 1) := by
          have hsum4 := summable_prod_exp_neg_div (m + 1) (show (0 : ℝ) < 4 * κ by positivity)
          calc ∑ rads ∈ keptRads (m + 1) R,
                (((m + 1 : ℕ) : ℝ) * (4 * (∑ s : Fin (m + 1), (rads s : ℝ)) + 1) ^ m) *
                  Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (2 * κ))
              ≤ ∑ rads ∈ keptRads (m + 1) R,
                  ((m + 1 : ℕ) : ℝ) * (16 * κ * ((m + 1 : ℕ) : ℝ) + 1) ^ m *
                    Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (4 * κ)) := by
                refine Finset.sum_le_sum fun rads _ => ?_
                have hSnn : 0 ≤ ∑ s : Fin (m + 1), (rads s : ℝ) :=
                  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
                have hle := poly_mul_exp_le (Nat.succ_pos m) hκ hSnn
                calc (((m + 1 : ℕ) : ℝ) * (4 * (∑ s : Fin (m + 1), (rads s : ℝ)) + 1) ^ m) *
                        Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (2 * κ))
                    = ((m + 1 : ℕ) : ℝ) * ((4 * (∑ s : Fin (m + 1), (rads s : ℝ)) + 1) ^ m *
                        Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (2 * κ))) := by ring
                  _ ≤ ((m + 1 : ℕ) : ℝ) * ((16 * κ * ((m + 1 : ℕ) : ℝ) + 1) ^ m *
                        Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (4 * κ))) :=
                      mul_le_mul_of_nonneg_left hle hq_pos.le
                  _ = _ := by ring
            _ = ((m + 1 : ℕ) : ℝ) * (16 * κ * ((m + 1 : ℕ) : ℝ) + 1) ^ m *
                  ∑ rads ∈ keptRads (m + 1) R,
                    Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (4 * κ)) := by
                rw [← Finset.mul_sum]
            _ ≤ ((m + 1 : ℕ) : ℝ) * (16 * κ * ((m + 1 : ℕ) : ℝ) + 1) ^ m *
                  ∑' rads : Fin (m + 1) → ℕ,
                    Real.exp (-(∑ s : Fin (m + 1), (rads s : ℝ)) / (4 * κ)) := by
                refine mul_le_mul_of_nonneg_left
                  (hsum4.1.sum_le_tsum (keptRads (m + 1) R) fun _ _ => (Real.exp_pos _).le)
                  (by positivity)
            _ ≤ ((m + 1 : ℕ) : ℝ) * (16 * κ * ((m + 1 : ℕ) : ℝ) + 1) ^ m *
                  (1 + 4 * κ) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left hsum4.2 (by positivity)
        calc (2 : ℝ) ^ m * ∑ p ∈ keptPairs n (m + 1) R,
              (if l ∈ Finset.univ.image p.1 then
                Real.exp (-(∑ s : Fin (m + 1), (p.2 s : ℝ)) / (2 * κ))
              else 0)
            ≤ (2 : ℝ) ^ m *
                (((m + 1 : ℕ) : ℝ) * (16 * κ * ((m + 1 : ℕ) : ℝ) + 1) ^ m *
                  (1 + 4 * κ) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left (hgroup.trans habsorb) (by positivity)
          _ = D := by dsimp only [D]; rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    let g : ℝ := D ^ ((1 : ℝ) / (q : ℝ))
    have hg_pos : 0 < g := Real.rpow_pos_of_pos hD_pos _
    have hg_pow : g ^ q = D := by
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, one_div_mul_cancel hq_pos.ne',
        Real.rpow_one]
    have hres := hunscaled.rescale hg_pos
    have hcmul : g * c = c * g := mul_comm g c
    have hdiv : D / g ^ q = 1 := by rw [hg_pow, div_self hD_pos.ne']
    rwa [hcmul, hdiv] at hres
  -- Part 3: Exponential truncation error bound
  have hV_err : ‖V - rightIterComm q H‖ ≤
      (2 : ℝ) ^ (q - 1) * c ^ q * (16 * κ * (q : ℝ) + 1) ^ (q - 1) * (1 + 4 * κ) ^ q *
        (n : ℝ) * Real.exp (-(R : ℝ) / (4 * κ)) := by
    have hH_expand : rightIterComm q H =
        ∑ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
          ∑' rads : Fin q → ℕ, rightIterComm q (fun s => f s (sites s) (rads s)) := by
      -- First expand finite sums over sites
      have hfin : ∀ {m : ℕ}, 1 ≤ m → ∀ (g : Fin m → ℕ → QubitOp n),
          rightIterComm m (fun s => ∑ i ∈ Lattice n, g s i) =
            ∑ sites ∈ Fintype.piFinset (fun _ : Fin m => Lattice n),
              rightIterComm m (fun s => g s (sites s)) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero =>
            intro g
            let e : ℕ → (Fin 1 → ℕ) := fun i _ => i
            rw [rightIterComm_one]
            refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
            · intro i hi; rw [Fintype.mem_piFinset]; intro _; exact hi
            · intro i₁ _ i₂ _ h; exact congrFun h 0
            · intro sites hsites
              refine ⟨sites 0, (Fintype.mem_piFinset.mp hsites) 0, ?_⟩
              funext s; rw [Fin.eq_zero s]
            · intro i _; simp [e, rightIterComm_one]
          | succ m =>
            intro g
            rw [rightIterComm_succ_succ, ihm (Nat.succ_pos m) (fun s => g s.succ)]
            have hlie_fin : ⁅∑ i ∈ Lattice n, g 0 i,
                  ∑ sites' ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Lattice n),
                    rightIterComm (m + 1) (fun s => g s.succ (sites' s))⁆ =
                ∑ i ∈ Lattice n, ∑ sites' ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Lattice n),
                  ⁅g 0 i, rightIterComm (m + 1) (fun s => g s.succ (sites' s))⁆ := by
              rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => (Ring.lie_def _ _).symm
            rw [hlie_fin, ← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => Fin.cons (α := fun _ => ℕ) p.1 p.2) ?_ ?_ ?_ ?_
            · intro p hp
              rw [Finset.mem_product, Fintype.mem_piFinset] at hp
              rw [Fintype.mem_piFinset]
              exact Fin.cases hp.1 hp.2
            · intro p₁ _ p₂ _ h
              ext s
              · exact congrFun h 0
              · exact congrFun h s.succ
            · intro sites hsites
              rw [Fintype.mem_piFinset] at hsites
              refine ⟨(sites 0, fun s => sites s.succ),
                Finset.mem_product.mpr ⟨hsites 0, Fintype.mem_piFinset.mpr fun s => hsites s.succ⟩,
                ?_⟩
              funext s; refine Fin.cases rfl (fun _ => rfl) s
            · intro p _; simp [rightIterComm_succ_succ]
      rw [hfin hq (fun s i => ∑' r : ℕ, f s i r)]
      refine Finset.sum_congr rfl fun sites hsites => ?_
      have hlat := Fintype.mem_piFinset.mp hsites
      have hsum_s : ∀ s : Fin q, Summable (fun r : ℕ => ‖f s (sites s) r‖) := fun s =>
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => (hf s (sites s) (hlat s) r).2)
          ((summable_exp_neg_div hκ).mul_left c)
      exact (hasSum_rightIterComm_rads hq (fun s => f s (sites s)) hsum_s).2.symm
    have hV_sites : V =
        ∑ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
          ∑ rads ∈ keptRads q R, rightIterComm q (fun s => f s (sites s) (rads s)) := by
      dsimp only [V]
      rw [sum_approxIterCommSite_eq hq f]
      unfold keptPairs
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun sites hsites => Finset.sum_congr rfl fun rads _ => ?_
      by_cases hconn : isConnectedDiam n q sites rads
      · simp [hconn]
      · simp only [hconn, ↓reduceIte]
        by_contra hne
        have hlat := Fintype.mem_piFinset.mp hsites
        have hdiam := (lie_iter_support_diam q hq sites rads
          (fun s => f s (sites s) (rads s)) hlat
          (fun s => (hf s (sites s) (hlat s) (rads s)).1)).2 (Ne.symm hne)
        exact hconn hdiam
    have hdiff_eq : rightIterComm q H - V =
        ∑ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
          ∑' rads : Fin q → ℕ,
            if rads ∈ keptRads q R then (0 : QubitOp n)
            else rightIterComm q (fun s => f s (sites s) (rads s)) := by
      rw [hH_expand, hV_sites, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun sites hsites => ?_
      have hlat := Fintype.mem_piFinset.mp hsites
      have hsum_s : ∀ s : Fin q, Summable (fun r : ℕ => ‖f s (sites s) r‖) := fun s =>
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => (hf s (sites s) (hlat s) r).2)
          ((summable_exp_neg_div hκ).mul_left c)
      have htot := (hasSum_rightIterComm_rads hq (fun s => f s (sites s)) hsum_s).1.of_norm
      have hkept_sum : HasSum (fun rads : Fin q → ℕ =>
            if rads ∈ keptRads q R then rightIterComm q (fun s => f s (sites s) (rads s)) else 0)
          (∑ rads ∈ keptRads q R, rightIterComm q (fun s => f s (sites s) (rads s))) := by
        have h : HasSum (fun rads : Fin q → ℕ =>
              if rads ∈ keptRads q R then
                rightIterComm q (fun s => f s (sites s) (rads s))
              else 0)
            (∑ rads ∈ keptRads q R,
              if rads ∈ keptRads q R then
                rightIterComm q (fun s => f s (sites s) (rads s))
              else 0) :=
          hasSum_sum_of_ne_finset_zero (fun b hb => ite_eq_right_iff.mpr fun h => absurd h hb)
        simpa [Finset.sum_ite_mem] using h
      have hsub_sum := htot.hasSum.sub hkept_sum
      have hfun_eq : (fun rads : Fin q → ℕ =>
            rightIterComm q (fun s => f s (sites s) (rads s)) -
              if rads ∈ keptRads q R then
                rightIterComm q (fun s => f s (sites s) (rads s))
              else 0) =
          fun rads => if rads ∈ keptRads q R then (0 : QubitOp n)
            else rightIterComm q (fun s => f s (sites s) (rads s)) := by
        funext rads; split_ifs <;> simp
      rw [hfun_eq] at hsub_sum
      exact hsub_sum.tsum_eq.symm
    have hsum4 := summable_prod_exp_neg_div q (show (0 : ℝ) < 4 * κ by positivity)
    have hnorm_tail : ∀ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
        ‖∑' rads : Fin q → ℕ,
            if rads ∈ keptRads q R then (0 : QubitOp n)
            else rightIterComm q (fun s => f s (sites s) (rads s))‖ ≤
        ∑' rads : Fin q → ℕ,
          if rads ∉ keptRads q R ∧ isConnectedDiam n q sites rads then
            (2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)
          else 0 := by
      intro sites hsites
      have hlat := Fintype.mem_piFinset.mp hsites
      have hsum_s : ∀ s : Fin q, Summable (fun r : ℕ => ‖f s (sites s) r‖) := fun s =>
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => (hf s (sites s) (hlat s) r).2)
          ((summable_exp_neg_div hκ).mul_left c)
      have hnorm_all := (hasSum_rightIterComm_rads hq (fun s => f s (sites s)) hsum_s).1
      have hnorm_drop : Summable (fun rads : Fin q → ℕ =>
          ‖if rads ∈ keptRads q R then (0 : QubitOp n)
            else rightIterComm q (fun s => f s (sites s) (rads s))‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun rads => ?_) hnorm_all
        split_ifs
        · simp
        · exact le_rfl
      have hmaj : Summable (fun rads : Fin q → ℕ =>
          if rads ∉ keptRads q R ∧ isConnectedDiam n q sites rads then
            (2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)
          else 0) := by
        have hsumκ := (summable_prod_exp_neg_div q hκ).1.mul_left ((2 : ℝ) ^ (q - 1) * c ^ q)
        refine Summable.of_nonneg_of_le (fun rads => by split_ifs <;> positivity)
          (fun rads => by
            split_ifs
            · exact le_rfl
            · positivity) hsumκ
      calc ‖∑' rads : Fin q → ℕ,
              if rads ∈ keptRads q R then (0 : QubitOp n)
              else rightIterComm q (fun s => f s (sites s) (rads s))‖
          ≤ ∑' rads : Fin q → ℕ,
              ‖if rads ∈ keptRads q R then (0 : QubitOp n)
                else rightIterComm q (fun s => f s (sites s) (rads s))‖ :=
            norm_tsum_le_tsum_norm hnorm_drop
        _ ≤ ∑' rads : Fin q → ℕ,
              if rads ∉ keptRads q R ∧ isConnectedDiam n q sites rads then
                (2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)
              else 0 := by
            refine hnorm_drop.tsum_le_tsum (fun rads => ?_) hmaj
            by_cases hmem : rads ∈ keptRads q R
            · simp [hmem]
            · simp only [hmem, ↓reduceIte, not_false_eq_true, true_and]
              by_cases hconn : isConnectedDiam n q sites rads
              · simp only [hconn, ↓reduceIte]
                have hbd := norm_rightIterComm_le hq (fun s => f s (sites s) (rads s))
                have hprod_le : (∏ s : Fin q, ‖f s (sites s) (rads s)‖) ≤
                    c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ) := by
                  have hprod_le_aux : ∀ {s : Finset (Fin q)} {u v : Fin q → ℝ},
                      (∀ i ∈ s, 0 ≤ u i) → (∀ i ∈ s, u i ≤ v i) →
                      ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := fun {s} => by
                    induction s using Finset.induction_on with
                    | empty => intros; simp
                    | insert a s ha ihs =>
                      intro u v hu huv
                      rw [Finset.prod_insert ha, Finset.prod_insert ha]
                      exact mul_le_mul (huv a (Finset.mem_insert_self _ _))
                        (ihs (fun i hi => hu i (Finset.mem_insert_of_mem hi))
                          (fun i hi => huv i (Finset.mem_insert_of_mem hi)))
                        (Finset.prod_nonneg fun i hi => hu i (Finset.mem_insert_of_mem hi))
                        ((hu a (Finset.mem_insert_self _ _)).trans
                          (huv a (Finset.mem_insert_self _ _)))
                  calc ∏ s : Fin q, ‖f s (sites s) (rads s)‖
                      ≤ ∏ s : Fin q, (c * Real.exp (-(rads s : ℝ) / κ)) :=
                        hprod_le_aux (fun _ _ => norm_nonneg _)
                          fun s _ => (hf s (sites s) (hlat s) (rads s)).2
                    _ = c ^ q * ∏ s : Fin q, Real.exp (-(rads s : ℝ) / κ) := by
                        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                          Fintype.card_fin]
                    _ = c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ) := by
                        rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
                calc ‖rightIterComm q (fun s => f s (sites s) (rads s))‖
                    ≤ (2 : ℝ) ^ (q - 1) * ∏ s : Fin q, ‖f s (sites s) (rads s)‖ := hbd
                  _ ≤ (2 : ℝ) ^ (q - 1) * (c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)) :=
                      mul_le_mul_of_nonneg_left hprod_le (by positivity)
                  _ = _ := by ring
              · simp only [hconn, ↓reduceIte]
                have hzero : rightIterComm q (fun s => f s (sites s) (rads s)) = 0 := by
                  by_contra hne
                  exact hconn ((lie_iter_support_diam q hq sites rads
                    (fun s => f s (sites s) (rads s)) hlat
                    (fun s => (hf s (sites s) (hlat s) (rads s)).1)).2 hne)
                rw [hzero, norm_zero]
    have hmaj_all : ∀ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
        Summable (fun rads : Fin q → ℕ =>
          if rads ∉ keptRads q R ∧ isConnectedDiam n q sites rads then
            (2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)
          else 0) := fun sites _ => by
      have hsumκ := (summable_prod_exp_neg_div q hκ).1.mul_left ((2 : ℝ) ^ (q - 1) * c ^ q)
      exact Summable.of_nonneg_of_le (fun rads => by split_ifs <;> positivity)
        (fun rads => by
          split_ifs
          · exact le_rfl
          · positivity) hsumκ
    rw [norm_sub_rev, hdiff_eq]
    calc ‖∑ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
            ∑' rads : Fin q → ℕ,
              if rads ∈ keptRads q R then (0 : QubitOp n)
              else rightIterComm q (fun s => f s (sites s) (rads s))‖
        ≤ ∑ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
            ‖∑' rads : Fin q → ℕ,
              if rads ∈ keptRads q R then (0 : QubitOp n)
              else rightIterComm q (fun s => f s (sites s) (rads s))‖ := norm_sum_le _ _
      _ ≤ ∑ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
            ∑' rads : Fin q → ℕ,
              if rads ∉ keptRads q R ∧ isConnectedDiam n q sites rads then
                (2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)
              else 0 := Finset.sum_le_sum hnorm_tail
      _ = ∑' rads : Fin q → ℕ,
            ∑ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
              if rads ∉ keptRads q R ∧ isConnectedDiam n q sites rads then
                (2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)
              else 0 := (Summable.tsum_finsetSum hmaj_all).symm
      _ ≤ ∑' rads : Fin q → ℕ,
            ((2 : ℝ) ^ (q - 1) * c ^ q * (16 * κ * (q : ℝ) + 1) ^ (q - 1) * (n : ℝ) *
              Real.exp (-(R : ℝ) / (4 * κ))) *
              Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / (4 * κ)) := by
          refine (summable_sum hmaj_all).tsum_le_tsum (fun rads => ?_)
            (hsum4.1.mul_left _)
          by_cases hmem : rads ∈ keptRads q R
          · simp only [hmem, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
            positivity
          · have hgt : R < 2 * ∑ s : Fin q, rads s := by
              have := mt mem_keptRads.mpr hmem; omega
            have hR_le : (R : ℝ) / (4 * κ) ≤ (∑ s : Fin q, (rads s : ℝ)) / (2 * κ) := by
              have hcast : (R : ℝ) ≤ 2 * ∑ s : Fin q, (rads s : ℝ) := by
                exact_mod_cast hgt.le
              have hEq : (2 * ∑ s : Fin q, (rads s : ℝ)) / (4 * κ) =
                  (∑ s : Fin q, (rads s : ℝ)) / (2 * κ) := by field_simp [hκ.ne']; ring
              rw [← hEq]
              exact div_le_div_of_nonneg_right hcast (by positivity)
            have hexp_split : Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ) ≤
                Real.exp (-(R : ℝ) / (4 * κ)) *
                  Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / (2 * κ)) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hsum_eq : -(∑ s : Fin q, (rads s : ℝ)) / κ =
                  -(∑ s : Fin q, (rads s : ℝ)) / (2 * κ) +
                    -(∑ s : Fin q, (rads s : ℝ)) / (2 * κ) := by
                field_simp [hκ.ne']; ring
              rw [hsum_eq, neg_div, neg_div]
              linarith
            have hrew : (∑ sites ∈ Fintype.piFinset (fun _ : Fin q => Lattice n),
                  if rads ∉ keptRads q R ∧ isConnectedDiam n q sites rads then
                    (2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)
                  else 0) =
                (((Fintype.piFinset fun _ : Fin q => Lattice n).filter
                  (fun sites => isConnectedDiam n q sites rads)).card : ℝ) *
                  ((2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ)) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
              refine Finset.sum_congr rfl fun sites _ => by simp [hmem]
            rw [hrew]
            have hcard : (((Fintype.piFinset fun _ : Fin q => Lattice n).filter
                  (fun sites => isConnectedDiam n q sites rads)).card : ℝ) ≤
                (n : ℝ) * (4 * (∑ s : Fin q, (rads s : ℝ)) + 1) ^ (q - 1) := by
              have h := card_connected_sites_le (n := n) hq rads
              have h' : (((Fintype.piFinset fun _ : Fin q => Lattice n).filter
                    (fun sites => isConnectedDiam n q sites rads)).card : ℝ) ≤
                  ((n * (4 * (∑ s : Fin q, rads s) + 1) ^ (q - 1) : ℕ) : ℝ) := by
                exact_mod_cast h
              simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum,
                Nat.cast_one] using h'
            have hSnn : 0 ≤ ∑ s : Fin q, (rads s : ℝ) :=
              Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            have habs := poly_mul_exp_le hq hκ hSnn
            calc (((Fintype.piFinset fun _ : Fin q => Lattice n).filter
                    (fun sites => isConnectedDiam n q sites rads)).card : ℝ) *
                  ((2 : ℝ) ^ (q - 1) * c ^ q * Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / κ))
                ≤ ((n : ℝ) * (4 * (∑ s : Fin q, (rads s : ℝ)) + 1) ^ (q - 1)) *
                    ((2 : ℝ) ^ (q - 1) * c ^ q *
                      (Real.exp (-(R : ℝ) / (4 * κ)) *
                        Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / (2 * κ)))) :=
                  mul_le_mul hcard (mul_le_mul_of_nonneg_left hexp_split (by positivity))
                    (by positivity) (by positivity)
              _ = ((2 : ℝ) ^ (q - 1) * c ^ q * (n : ℝ) * Real.exp (-(R : ℝ) / (4 * κ))) *
                    ((4 * (∑ s : Fin q, (rads s : ℝ)) + 1) ^ (q - 1) *
                      Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / (2 * κ))) := by ring
              _ ≤ ((2 : ℝ) ^ (q - 1) * c ^ q * (n : ℝ) * Real.exp (-(R : ℝ) / (4 * κ))) *
                    ((16 * κ * (q : ℝ) + 1) ^ (q - 1) *
                      Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / (4 * κ))) :=
                  mul_le_mul_of_nonneg_left habs (by positivity)
              _ = _ := by ring
      _ = ((2 : ℝ) ^ (q - 1) * c ^ q * (16 * κ * (q : ℝ) + 1) ^ (q - 1) * (n : ℝ) *
            Real.exp (-(R : ℝ) / (4 * κ))) *
          ∑' rads : Fin q → ℕ, Real.exp (-(∑ s : Fin q, (rads s : ℝ)) / (4 * κ)) :=
          tsum_mul_left
      _ ≤ ((2 : ℝ) ^ (q - 1) * c ^ q * (16 * κ * (q : ℝ) + 1) ^ (q - 1) * (n : ℝ) *
            Real.exp (-(R : ℝ) / (4 * κ))) * (1 + 4 * κ) ^ q :=
          mul_le_mul_of_nonneg_left hsum4.2 (by positivity)
      _ = (2 : ℝ) ^ (q - 1) * c ^ q * (16 * κ * (q : ℝ) + 1) ^ (q - 1) * (1 + 4 * κ) ^ q *
            (n : ℝ) * Real.exp (-(R : ℝ) / (4 * κ)) := by ring
  exact ⟨hV_conc, hV_supp, hV_err⟩

/-- Lemma `lem:commutators-between-1-local-Ham` (Appendix D, lines 916–977):
for any `q ≥ 1` concentrated `1`-local Hamiltonians `H 0, …, H (q - 1) ∈ H(c, κ, 1, 1)`
(`0 ≤ c`, `0 < κ`) and any `R ≥ 1`, there exist site-indexed operators `V_i` supported on
at most `q + R` qubits whose sum `V = ∑ i ∈ Lattice n, V_i` satisfies:
1. `V ∈ H(c_q, 2^q κ, q, 1)` with `c_q` depending only on `(c, κ, q)`,
2. each `V_i` is supported on a subset `S_i ⊆ Lattice n` of cardinality `≤ q + R`, and
3. `‖V - rightIterComm q H‖ ≤ C_q * n * exp (-R / (4 κ))` with `C_q` depending only on
   `(c, κ, q)`. -/
theorem approx_iterated_lie_concentrated_one_local {n q R : ℕ} {c κ : ℝ}
    (hq : 1 ≤ q) (hc : 0 ≤ c) (hκ : 0 < κ)
    (H : Fin q → QubitOp n) (hH : ∀ s, IsConcentratedHam n c κ 1 1 (H s)) :
    let D : ℝ := (2 : ℝ) ^ (q - 1) * (q : ℝ) * (16 * κ * (q : ℝ) + 1) ^ (q - 1) *
      (1 + 4 * κ) ^ q
    ∃ V_site : ℕ → QubitOp n,
      IsConcentratedHam n (c * D ^ ((1 : ℝ) / (q : ℝ))) (2 ^ q * κ) q 1
        (∑ i ∈ Lattice n, V_site i) ∧
      (∀ i ∈ Lattice n, ∃ S : Finset ℕ,
        S ⊆ Lattice n ∧ S.card ≤ q + R ∧ SupportedOn n S (V_site i)) ∧
      ‖(∑ i ∈ Lattice n, V_site i) - rightIterComm q H‖ ≤
        (2 : ℝ) ^ (q - 1) * c ^ q * (16 * κ * (q : ℝ) + 1) ^ (q - 1) * (1 + 4 * κ) ^ q *
          (n : ℝ) * Real.exp (-(R : ℝ) / (4 * κ)) := by
  have hdec : ∀ s : Fin q, ∃ f : ℕ → ℕ → QubitOp n,
      (∀ i ∈ Lattice n, ∀ r : ℕ,
        SupportedOn n (ball n i r) (f i r) ∧ ‖f i r‖ ≤ c * Real.exp (-(r : ℝ) / κ)) ∧
      H s = ∑ i ∈ Lattice n, ∑' r : ℕ, f i r :=
    fun s => exists_site_decomp_of_isConcentratedHam_one hc (hH s)
  choose f hf hHeq using hdec
  have hres := approx_iterated_lie_of_site_decomp (R := R) hq hc hκ f hf
  have hHfun : (fun s => ∑ i ∈ Lattice n, ∑' r : ℕ, f s i r) = H :=
    funext fun s => (hHeq s).symm
  refine ⟨approxIterCommSite q R f, hres.1, fun i hi =>
    ⟨intervalSupp n q R i, intervalSupp_subset_lattice n q R i,
      card_intervalSupp_le n q R i, hres.2.1 i hi⟩, ?_⟩
  simpa only [hHfun] using hres.2.2

end MainCommutatorLemma

end Papers.arxiv_2404_02966
