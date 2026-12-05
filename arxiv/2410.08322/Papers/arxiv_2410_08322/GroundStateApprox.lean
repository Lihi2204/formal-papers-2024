module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08322.DistinguishableGeneralPSA
public import Papers.arxiv_2410_08322.DistinguishableSpecialPSA
public import Papers.arxiv_2410_08322.FermionicHamiltonians
public import Papers.arxiv_2410_08322.FermionicMonogamy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Mode-Product Approximations to Fermionic Ground States

Formalizes Section 5 of Krumnow–Zimborás–Eisert, `arXiv:2410.08322v1`:
- `modeProductEnergyError`: normalized mode-product approximation error
  `(minModeProductEnergy H - groundStateEnergy H) / |E|` (Formalization Note 2 repaired sign);
- Theorem 11 (`fermionic_ground_state_approx_of_bounds_split`,
  `fermionic_ground_state_approx_of_bounds`,
  `fermionic_ground_state_product_approx_quarter`, `fermionic_ground_state_product_approx`);
- Formalization Note 2 counterexamples (`ground_state_approx_literal_sign_counterexample`,
  `argmin_step_literal_sign_counterexample`) refuting the reversed sign in Theorem 11,
  Eq. (24), and the `argmin` proof step (L694);
- Corollary 12 (`fermionic_ground_state_general_graph_sharp`,
  `fermionic_ground_state_general_graph`) for two-local fermionic Hamiltonians on general graphs;
- Corollary 13 (`fermionic_ground_state_regular`, `fermionic_ground_state_spinless_fermi_hubbard`,
  `fermionic_ground_state_star`) covering `c`-regular graphs, the `D`-dimensional periodic spinless
  Fermi–Hubbard model on a square lattice, and star graphs.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2410_08322

/-! ### Section 1: Mode-Product Energy Error and Core Ground-State Approximation Engine -/

section CoreApproximation

/-- Normalized mode-product approximation error
`(minModeProductEnergy H - groundStateEnergy H) / |E|` (Formalization Note 2 repaired sign). -/
def modeProductEnergyError {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) : ℝ :=
  (minModeProductEnergy H - groundStateEnergy H) / (G.edgeFinset.card : ℝ)

/-- Definitional expansion of `modeProductEnergyError`. -/
theorem modeProductEnergyError_def {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    modeProductEnergyError G H =
      (minModeProductEnergy H - groundStateEnergy H) / (G.edgeFinset.card : ℝ) := by
  rw [modeProductEnergyError]

/-- Evaluation of `modeProductEnergyError`. -/
@[simp] theorem modeProductEnergyError_apply {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    modeProductEnergyError G H =
      (minModeProductEnergy H - groundStateEnergy H) / (G.edgeFinset.card : ℝ) :=
  modeProductEnergyError_def G H

/-- `modeProductEnergyError` is always nonnegative. -/
theorem modeProductEnergyError_nonneg {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    0 ≤ modeProductEnergyError G H :=
  (modeProductEnergyError_def G H).symm ▸ div_nonneg
    (sub_nonneg.mpr (groundStateEnergy_le_minModeProductEnergy H)) (Nat.cast_nonneg _)

/-- Any mode-product state `σ` with bounded energy error yields the corresponding upper bound on
`modeProductEnergyError G H`. -/
theorem modeProductEnergyError_le_of_exists {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Matrix (FockConfig V p) (FockConfig V p) ℂ} {B : ℝ}
    (hB : ∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ ∧
      (energyExpectation H σ - groundStateEnergy H) / (G.edgeFinset.card : ℝ) ≤ B) :
    modeProductEnergyError G H ≤ B := by
  obtain ⟨σ, hσ, hle⟩ := hB; rw [modeProductEnergyError_def]
  exact (div_le_div_of_nonneg_right (sub_le_sub_right
    (minModeProductEnergy_le_energyExpectation H hσ) _) (Nat.cast_nonneg _)).trans hle

private lemma real_exists_le_of_convex_combo {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℝ)
    (hw₀ : ∀ r ∈ s, 0 ≤ w r) (hw₁ : ∑ r ∈ s, w r = 1) : ∃ r ∈ s, f r ≤ ∑ j ∈ s, w j * f j := by
  classical
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, Finset.sum_empty] at hw₁; exact zero_ne_one hw₁
  obtain ⟨m, hm, hm_min⟩ := Finset.exists_min_image s f hs
  exact ⟨m, hm, (by rw [← Finset.sum_mul, hw₁, one_mul] : f m = ∑ j ∈ s, w j * f m).trans_le
    (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hm_min j hj) (hw₀ j hj))⟩

private lemma spinTwoSiteRdm_eq_twoSiteRdm_local {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j) :
    spinTwoSiteRdm ρ i j hij = twoSiteRdm ρ i j hij := by
  ext a b; rw [twoSiteRdm_apply]
  have htr : (spinTwoSiteRdm ρ i j hij * Matrix.single b a (1 : ℂ)).trace =
      spinTwoSiteRdm ρ i j hij a b := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single a (fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx.symm])
      (by simp), Finset.sum_eq_single b (fun _ _ hy ↦ by simp [hy.symm]) (by simp)]; simp
  let mkCfg : (SiteConfig p × SiteConfig p) ×
      ({v : V // v ∉ ({i, j} : Finset V)} → SiteConfig p) ≃ FockConfig V p :=
    { toFun := fun ⟨r, ζ⟩ v ↦ if h₁ : v = i then r.1 else if h₂ : v = j then r.2
        else ζ ⟨v, by simp [h₁, h₂]⟩
      invFun := fun x ↦ ((x i, x j), fun v ↦ x v.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
        (funext fun v ↦ by simp [show v.1 ≠ i ∧ v.1 ≠ j by simpa [not_or] using v.2])
      right_inv := fun x ↦ funext fun v ↦ by
        by_cases h₁ : v = i <;> by_cases h₂ : v = j <;> simp [h₁, h₂, hij.symm] }
  have hmk_off (r) (ζ) (k : {k : V // k ≠ i ∧ k ≠ j}) :
      mkCfg (r, ζ) k.1 = ζ ⟨k.1, by simp [k.2.1, k.2.2]⟩ := by simp [mkCfg, k.2.1, k.2.2]
  have hmk_pair (r) (ζ) : (mkCfg (r, ζ) i, mkCfg (r, ζ) j) = r := by
    rcases r with ⟨_, _⟩; simp [mkCfg, hij.symm]
  rw [← htr, trace_spinTwoSiteRdm_mul]; simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, spinTwoSiteLift_apply, Matrix.single_apply]
  rw [← mkCfg.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single a
    (fun r _ hr ↦ Finset.sum_eq_zero fun ζ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hmk_pair r ζ, hr.symm]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [← mkCfg.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single b
    (fun r _ hr ↦ Finset.sum_eq_zero fun ζ' _ ↦ by simp [hmk_pair r ζ', hr.symm])
    (fun h ↦ absurd (Finset.mem_univ b) h), Finset.sum_eq_single ζ (fun ζ' _ hζ' ↦ by
      simp [show (fun k : {k : V // k ≠ i ∧ k ≠ j} ↦ mkCfg (b, ζ') k.1) ≠
        (fun k ↦ mkCfg (a, ζ) k.1) from fun h ↦ hζ' <| by
          ext v α; have hv : v.1 ≠ i ∧ v.1 ≠ j := by simpa [not_or] using v.2
          have h' := congrFun (congrFun h ⟨v.1, hv.1, hv.2⟩) α; rwa [hmk_off, hmk_off] at h'])
      (fun h ↦ absurd (Finset.mem_univ ζ) h)]
  simp only [hmk_off, hmk_pair, ite_true, and_self, mul_one]; rfl

private lemma twoSiteRdm_eq_fermionic_of_pc {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j) :
    twoSiteRdm (parityChannel X) i j hij = fermionicTwoSiteRdm (parityChannel X) i j hij :=
  ((fermionicTwoSiteRdm_eq_spinTwoSiteRdm_of_isTotallyEven (parityChannel_idem X) i j hij).trans
    (spinTwoSiteRdm_eq_twoSiteRdm_local (parityChannel X) i j hij)).symm

private lemma parityChannel_add {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (X Y : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    parityChannel (X + Y) = parityChannel X + parityChannel Y := by
  ext; simp [parityChannel_apply, mul_add]

private lemma re_trace_twoSite_parityDiff_split {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (h_odd h_even h_shift : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (ρ₀ τ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j)
    (heven : twoSiteParityChannel h_even = h_even)
    (hshift : ∃ c : ℝ, h_shift = (c : ℂ) • (1 : Matrix (SiteConfig p × SiteConfig p) _ ℂ))
    (hρ₀ : IsFermionicState ρ₀) (hτ : τ.IsDensityMatrix) :
    Complex.re ((h_odd + h_even) * (fermionicTwoSiteRdm (parityChannel τ) i j hij -
          fermionicTwoSiteRdm ρ₀ i j hij)).trace ≤
      ‖h_odd‖ * fermionicPairCorr ρ₀ i j +
        ‖h_odd + h_even - h_shift‖ * distinguishablePairDist (parityChannel ρ₀) τ i j := by
  let R₀ := fermionicTwoSiteRdm ρ₀ i j hij
  let Rp := fermionicTwoSiteRdm (parityChannel ρ₀) i j hij
  let W := fermionicTwoSiteRdm (parityChannel τ) i j hij
  have hev0 : (h_even * (Rp - R₀)).trace = 0 := by
    rw [show Rp = twoSiteParityChannel R₀ from fermionicTwoSiteRdm_parityChannel ρ₀ i j hij,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm h_even,
      trace_twoSiteParityChannel_mul, heven, Matrix.trace_mul_comm, sub_self]
  obtain ⟨c, hc⟩ := hshift
  have hsh0 : (h_shift * (W - Rp)).trace = 0 := by
    rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
      trace_fermionicTwoSiteRdm, trace_fermionicTwoSiteRdm, trace_parityChannel,
      trace_parityChannel, hτ.trace, hρ₀.1.trace, sub_self, smul_zero]
  rw [show (h_odd + h_even) * (W - R₀) = (-h_odd) * (R₀ - Rp) + h_even * (Rp - R₀) +
      (-(h_odd + h_even - h_shift)) * (Rp - W) + h_shift * (W - Rp) by noncomm_ring,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hev0, hsh0, add_zero, add_zero,
    Complex.add_re]
  refine add_le_add (by rw [fermionicPairCorr_of_ne ρ₀ hij, ← norm_neg h_odd]; exact
      (le_abs_self _).trans (re_trace_mul_le_opNorm_mul_schattenNorm_one _ _)) ?_
  rw [← norm_neg (h_odd + h_even - h_shift)]
  refine ((le_abs_self _).trans (re_trace_mul_le_opNorm_mul_schattenNorm_one _ _)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  dsimp only [Rp, W]; rw [← twoSiteRdm_eq_fermionic_of_pc ρ₀ i j hij,
    ← twoSiteRdm_eq_fermionic_of_pc τ i j hij, distinguishablePairDist_of_ne _ τ hij]
  simpa only [parityChannel_idem] using
    schattenNorm_one_twoSiteRdm_parityChannel_sub_le (parityChannel ρ₀) τ i j hij

private lemma sum_attach_orientedEdges_eq {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    (∑ q ∈ (orientedEdges G).attach, f s(q.1.1, q.1.2)) = ∑ e ∈ G.edgeFinset, f e := by
  rw [Finset.sum_attach (orientedEdges G) (fun q ↦ f s(q.1, q.2))]
  have himg : (orientedEdges G).image (fun q : V × V ↦ s(q.1, q.2)) = G.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_image, mem_orientedEdges, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Sym2.eq_iff]
    refine ⟨by rintro ⟨⟨_, _⟩, ⟨_, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [hab, hab.symm], ?_⟩
    intro huv; rcases lt_trichotomy u v with h | rfl | h
    exacts [⟨(u, v), ⟨h, huv⟩, Or.inl ⟨rfl, rfl⟩⟩, absurd huv (G.loopless.irrefl u),
      ⟨(v, u), ⟨h, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩]
  conv_rhs => rw [← himg]
  refine (Finset.sum_image fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ ?_).symm
  simp only [Finset.mem_coe, mem_orientedEdges] at h₁ h₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, absurd (lt_trans h₁.1 h₂.1) (lt_irrefl _)]

/-- Core Section 5 approximation engine with split odd/even interaction bounds and scalar shift. -/
theorem fermionic_ground_state_approx_of_bounds_split {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_odd h_even h_shift :
      V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (hvalid : IsValidTwoLocalTerms G (fun i j ↦ h_odd i j + h_even i j))
    (heven : ∀ i j, i < j → G.Adj i j → twoSiteParityChannel (h_even i j) = h_even i j)
    (hshift : ∀ i j, i < j → G.Adj i j →
      ∃ c : ℝ, h_shift i j = (c : ℂ) • (1 : Matrix (SiteConfig p × SiteConfig p) _ ℂ))
    {M_ferm M_dist δ_ferm δ_dist : ℝ} (hM_ferm : 0 ≤ M_ferm) (hM_dist : 0 ≤ M_dist)
    (hnorm_ferm : ∀ i j, i < j → G.Adj i j → ‖h_odd i j‖ ≤ M_ferm)
    (hnorm_dist : ∀ i j, i < j → G.Adj i j → ‖h_odd i j + h_even i j - h_shift i j‖ ≤ M_dist)
    (hferm : ∀ ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      IsFermionicState ρ → fermionicEdgeAvg G ρ ≤ δ_ferm)
    (hdist : ∀ ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      ρ.IsDensityMatrix → ∃ τ, IsSeparableState τ ∧ distinguishableEdgeAvg G ρ τ ≤ δ_dist) :
    ∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ ∧
      0 ≤ (energyExpectation (twoLocalHamiltonian G (fun i j ↦ h_odd i j + h_even i j)) σ -
        groundStateEnergy (twoLocalHamiltonian G (fun i j ↦ h_odd i j + h_even i j))) /
        (G.edgeFinset.card : ℝ) ∧
      (energyExpectation (twoLocalHamiltonian G (fun i j ↦ h_odd i j + h_even i j)) σ -
        groundStateEnergy (twoLocalHamiltonian G (fun i j ↦ h_odd i j + h_even i j))) /
        (G.edgeFinset.card : ℝ) ≤ M_ferm * δ_ferm + M_dist * δ_dist := by
  classical
  let H := twoLocalHamiltonian G (fun i j ↦ h_odd i j + h_even i j)
  obtain ⟨⟨ρ₀, hρ₀, hE_gs⟩, _⟩ := exists_isFermionicState_groundState
    (twoLocalHamiltonian_isHermitian hvalid) (commute_twoLocalHamiltonian_totalParity hvalid)
  obtain ⟨τ, hτ_sep, hτ_dist⟩ := hdist (parityChannel ρ₀) (parityChannel_isFermionicState hρ₀.1).1
  obtain ⟨s, w, σ_site, hw₀, hw₁, hσ_dm, hτ_eq⟩ := hτ_sep.exists_finset_convex_combo
  let ω_site := fun r ↦ parityChannel (Matrix.piKronecker (σ_site r)); let ω := parityChannel τ
  have hω_eq : ω = ∑ r ∈ s, w r • ω_site r := by
    dsimp only [ω, ω_site]; rw [hτ_eq, parityChannel_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ext; simp [parityChannel_apply, Complex.real_smul]; ring
  obtain ⟨r₀, hr₀, hr₀_le⟩ := real_exists_le_of_convex_combo s w
    (fun r ↦ energyExpectation H (ω_site r)) hw₀ hw₁
  have hσ_prod : IsFermionicModeProductState (ω_site r₀) :=
    parityChannel_piKronecker_isFermionicModeProductState (hσ_dm r₀ hr₀)
  refine ⟨ω_site r₀, hσ_prod, div_nonneg (sub_nonneg.mpr
    (groundStateEnergy_le_energyExpectation H hσ_prod.isFermionicState)) (Nat.cast_nonneg _), ?_⟩
  have hE_diff_le : energyExpectation H (ω_site r₀) - groundStateEnergy H ≤
      energyExpectation H ω - energyExpectation H ρ₀ := by
    rw [hω_eq, energyExpectation_sum_smul_right] at *; linarith [hE_gs, hr₀_le]
  have hbound_sum : energyExpectation H ω - energyExpectation H ρ₀ ≤
      M_ferm * ∑ e ∈ G.edgeFinset, fermionicEdgeCorr ρ₀ e +
        M_dist * ∑ e ∈ G.edgeFinset, distinguishableEdgeDist (parityChannel ρ₀) τ e := by
    rw [energyExpectation_twoLocalHamiltonian, energyExpectation_twoLocalHamiltonian,
      ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (g := fun q ↦ M_ferm * fermionicEdgeCorr ρ₀ s(q.1.1, q.1.2) +
        M_dist * distinguishableEdgeDist (parityChannel ρ₀) τ s(q.1.1, q.1.2))
      fun q _ ↦ ?_).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_attach_orientedEdges_eq G (fermionicEdgeCorr ρ₀),
        sum_attach_orientedEdges_eq G (distinguishableEdgeDist (parityChannel ρ₀) τ)])
    have hq := (mem_orientedEdges G).mp q.2
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
    refine (re_trace_twoSite_parityDiff_split (h_odd q.1.1 q.1.2) (h_even q.1.1 q.1.2)
      (h_shift q.1.1 q.1.2) ρ₀ τ q.1.1 q.1.2 (ne_of_lt hq.1) (heven _ _ hq.1 hq.2)
      (hshift _ _ hq.1 hq.2) hρ₀ hτ_sep.isDensityMatrix).trans ?_
    rw [fermionicEdgeCorr_mk, distinguishableEdgeDist_mk]
    exact add_le_add (mul_le_mul_of_nonneg_right (hnorm_ferm _ _ hq.1 hq.2)
        (fermionicPairCorr_nonneg ρ₀ _ _))
      (mul_le_mul_of_nonneg_right (hnorm_dist _ _ hq.1 hq.2) (distinguishablePairDist_nonneg ..))
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hE0 | hEpos
  · have hferm_nn : 0 ≤ δ_ferm := by
      have h := hferm ρ₀ hρ₀; rw [fermionicEdgeAvg_eq_half_sum_siteCorr,
        sum_fermionicSiteCorr_eq_two_mul_sum_edgeCorr, hE0] at h; simpa using h
    rw [hE0, Nat.cast_zero, div_zero]; exact add_nonneg (mul_nonneg hM_ferm hferm_nn)
      (mul_nonneg hM_dist ((distinguishableEdgeAvg_nonneg G (parityChannel ρ₀) τ).trans hτ_dist))
  · have hEposR : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr hEpos
    refine (div_le_div_of_nonneg_right (hE_diff_le.trans hbound_sum) hEposR.le).trans ?_
    rw [add_div, mul_div_assoc, mul_div_assoc, show (∑ e ∈ G.edgeFinset,
        distinguishableEdgeDist (parityChannel ρ₀) τ e) / (G.edgeFinset.card : ℝ) =
        distinguishableEdgeAvg G (parityChannel ρ₀) τ by rw [distinguishableEdgeAvg_def]; ring,
      show (∑ e ∈ G.edgeFinset, fermionicEdgeCorr ρ₀ e) / (G.edgeFinset.card : ℝ) =
        fermionicEdgeAvg G ρ₀ by rw [fermionicEdgeAvg_eq_half_sum_siteCorr,
          sum_fermionicSiteCorr_eq_two_mul_sum_edgeCorr]; field_simp [hEposR.ne']]
    exact add_le_add (mul_le_mul_of_nonneg_left (hferm ρ₀ hρ₀) hM_ferm)
      (mul_le_mul_of_nonneg_left hτ_dist hM_dist)

/-- Uniform-norm specialization of `fermionic_ground_state_approx_of_bounds_split`. -/
theorem fermionic_ground_state_approx_of_bounds {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (hvalid : IsValidTwoLocalTerms G h) {M δ_ferm δ_dist : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ i j, i < j → G.Adj i j → ‖h i j‖ ≤ M)
    (hferm : ∀ ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      IsFermionicState ρ → fermionicEdgeAvg G ρ ≤ δ_ferm)
    (hdist : ∀ ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      ρ.IsDensityMatrix → ∃ τ, IsSeparableState τ ∧ distinguishableEdgeAvg G ρ τ ≤ δ_dist) :
    ∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ ∧
      0 ≤ (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ∧
      (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ≤
        M * (δ_ferm + δ_dist) := by
  have h0 : (fun i j ↦ h i j + (0 : Matrix (SiteConfig p × SiteConfig p) _ ℂ)) = h :=
    funext fun _ ↦ funext fun _ ↦ add_zero _
  simpa [h0, mul_add] using fermionic_ground_state_approx_of_bounds_split G h
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (by simpa [h0] using hvalid)
    (fun _ _ _ _ ↦ by rw [twoSiteParityChannel_eq_equiv, map_zero, show parityChannel
        (0 : Matrix (FockConfig (Fin 2) p) _ ℂ) = 0 from by ext; simp [parityChannel_apply],
      map_zero]) (fun _ _ _ _ ↦ ⟨0, by simp⟩) hM hM hnorm
    (fun i j hij hadj ↦ by simpa using hnorm i j hij hadj) hferm hdist

/-- Tightened vertex-cover **Theorem 11** (`Product approximations for fermions`, L666–671)
preserving the sharp `1 / 4` factor from `fermionic_monogamy_vertex_cover`, with the repaired
nonnegative error sign `(energyExpectation H σ - groundStateEnergy H) / |E|`. -/
theorem fermionic_ground_state_product_approx_quarter {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (hvalid : IsValidTwoLocalTerms G h) (hnorm : ∀ i j, i < j → G.Adj i j → ‖h i j‖ ≤ 1)
    {ε : ℝ} (hdist : ∀ ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      ρ.IsDensityMatrix → ∃ τ, IsSeparableState τ ∧ distinguishableEdgeAvg G ρ τ ≤ ε)
    (V' : Finset V) (hV' : IsVertexCover G V') :
    ∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ ∧
      0 ≤ (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ∧
      (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ≤
        (∑ i ∈ V', (2 : ℝ) ^ (4 * p) * Real.sqrt (G.degree i) /
          (4 * (G.edgeFinset.card : ℝ))) + ε := by
  simpa using fermionic_ground_state_approx_of_bounds G h hvalid zero_le_one hnorm
    (fun _ hρ ↦ fermionic_monogamy_vertex_cover G hρ hV') hdist

/-- **Theorem 11** (`Product approximations for fermions`, `FermionicDeFinetti.tex`, L666–671),
with the repaired nonnegative error `(energyExpectation H σ - groundStateEnergy H) / |E|`
(see Formalization Note 2 counterexamples below). -/
theorem fermionic_ground_state_product_approx {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (hvalid : IsValidTwoLocalTerms G h) (hnorm : ∀ i j, i < j → G.Adj i j → ‖h i j‖ ≤ 1)
    {ε : ℝ} (hdist : ∀ ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      ρ.IsDensityMatrix → ∃ τ, IsSeparableState τ ∧ distinguishableEdgeAvg G ρ τ ≤ ε)
    (V' : Finset V) (hV' : IsVertexCover G V') :
    ∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ ∧
      0 ≤ (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ∧
      (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ≤
        (∑ i ∈ V', (2 : ℝ) ^ (4 * p) * Real.sqrt (G.degree i) / (G.edgeFinset.card : ℝ)) + ε := by
  obtain ⟨σ, hσ, hnn, hle⟩ :=
    fermionic_ground_state_product_approx_quarter G h hvalid hnorm hdist V' hV'
  refine ⟨σ, hσ, hnn, hle.trans (add_le_add (Finset.sum_le_sum fun i _ ↦ by
    rw [mul_comm (4 : ℝ), ← div_div]; exact div_le_self (by positivity) (by norm_num)) le_rfl)⟩

end CoreApproximation

/-! ### Section 2: Formalization Note 2 Counterexamples to the Literal Paper Sign -/

section StatementDiscrepancyCounterexamples

private lemma fin_two_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

private lemma parityChannel_one_local {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ} :
    IsTotallyEven (1 : Matrix (FockConfig V p) (FockConfig V p) ℂ) := by
  ext x y; rw [parityChannel_apply, Matrix.one_apply]; split_ifs with h
  · subst h; rw [Finset.prod_eq_one fun j _ ↦ by rw [siteParitySign_mul_self]; norm_num, one_mul]
  · rw [mul_zero]

private lemma fermionicTwoSiteLift_fin2_injective {p : ℕ} :
    Function.Injective (fermionicTwoSiteLift (V := Fin 2) (p := p) 0 1 fin_two_zero_ne_one) := by
  have hM1 : fermionicTwoSiteRdm (1 : Matrix (FockConfig (Fin 2) p) _ ℂ) 0 1
      fin_two_zero_ne_one = 1 := by
    rw [(fermionicTwoSiteRdm_eq_spinTwoSiteRdm_of_isTotallyEven parityChannel_one_local 0 1
      fin_two_zero_ne_one).trans (spinTwoSiteRdm_eq_twoSiteRdm_local _ 0 1 fin_two_zero_ne_one)]
    ext a b; rw [twoSiteRdm_apply]
    have _ : Unique ({v : Fin 2 // v ∉ ({0, 1} : Finset (Fin 2))} → SiteConfig p) :=
      ⟨⟨fun v ↦ absurd v.2 (by obtain ⟨v0, hv⟩ := v; fin_cases v0 <;> simp at hv)⟩,
        fun _ ↦ funext fun v ↦ absurd v.2 (by obtain ⟨v0, hv⟩ := v; fin_cases v0 <;> simp at hv)⟩
    rw [Fintype.sum_unique]; simp only [Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right_iff.mpr fun hf ↦ absurd (Prod.ext
          (by simpa [fin_two_zero_ne_one] using congrFun hf 0)
          (by simpa [fin_two_zero_ne_one.symm] using congrFun hf 1)) hab,
        ite_eq_right_iff.mpr fun h ↦ absurd h hab]
  rw [injective_iff_map_eq_zero]; intro A hA
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp <| by
    rw [← Matrix.one_mul (Aᴴ * A), ← hM1, trace_fermionicTwoSiteRdm_mul, map_mul,
      ← Matrix.star_eq_conjTranspose, map_star, hA, star_zero, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.trace_zero]

private lemma lift_twoSiteMajorana_fin2 {p : ℕ} (t : Fin 2) (γ : Fin (2 * p)) :
    fermionicTwoSiteLift (V := Fin 2) (p := p) 0 1 fin_two_zero_ne_one
        (if t = 0 then twoSiteMajorana0 γ else twoSiteMajorana1 γ) = majoranaOp t γ := by
  fin_cases t
  exacts [fermionicTwoSiteLift_twoSiteMajorana0 0 1 fin_two_zero_ne_one γ,
    fermionicTwoSiteLift_twoSiteMajorana1 0 1 fin_two_zero_ne_one γ]

private lemma twoSiteMajorana_props {p : ℕ} :
    (∀ γ : Fin (2 * p), (twoSiteMajorana0 (p := p) γ).IsHermitian ∧
      (twoSiteMajorana1 (p := p) γ).IsHermitian ∧
      twoSiteMajorana0 (p := p) γ * twoSiteMajorana0 γ = 1 ∧
      twoSiteMajorana1 (p := p) γ * twoSiteMajorana1 γ = 1) ∧
    (∀ t₁ t₂ : Fin 2, ∀ γ δ : Fin (2 * p), (t₁, γ) ≠ (t₂, δ) →
      (if t₁ = 0 then twoSiteMajorana0 (p := p) γ else twoSiteMajorana1 γ) *
        (if t₂ = 0 then twoSiteMajorana0 (p := p) δ else twoSiteMajorana1 δ) =
      -((if t₂ = 0 then twoSiteMajorana0 (p := p) δ else twoSiteMajorana1 δ) *
        (if t₁ = 0 then twoSiteMajorana0 (p := p) γ else twoSiteMajorana1 γ))) := by
  refine ⟨fun γ ↦ ⟨?_, ?_, ?_, ?_⟩, fun t₁ t₂ γ δ hne ↦ ?_⟩ <;>
    apply fermionicTwoSiteLift_fin2_injective (p := p)
  · rw [← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
      fermionicTwoSiteLift_twoSiteMajorana0, (majoranaOp_isHermitian _ _).eq]
  · rw [← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
      fermionicTwoSiteLift_twoSiteMajorana1, (majoranaOp_isHermitian _ _).eq]
  · rw [map_mul, map_one, fermionicTwoSiteLift_twoSiteMajorana0, majoranaOp_mul_self]
  · rw [map_mul, map_one, fermionicTwoSiteLift_twoSiteMajorana1, majoranaOp_mul_self]
  · rw [map_neg, map_mul, map_mul, lift_twoSiteMajorana_fin2, lift_twoSiteMajorana_fin2]
    exact eq_neg_of_add_eq_zero_right (majoranaOp_anticommute hne.symm)

private lemma commute_twoSiteTotalParity_of_pair {p : ℕ} (t₁ t₂ : Fin 2) (γ δ : Fin (2 * p)) :
    Commute ((if t₁ = 0 then twoSiteMajorana0 (p := p) γ else twoSiteMajorana1 γ) *
      (if t₂ = 0 then twoSiteMajorana0 (p := p) δ else twoSiteMajorana1 δ))
      twoSiteTotalParity := by
  have hP2sq : twoSiteTotalParity (p := p) * twoSiteTotalParity = 1 :=
    fermionicTwoSiteLift_fin2_injective (p := p) <| by
      have h := fermionicTwoSiteLift_conj_totalParity (V := Fin 2) 0 1 fin_two_zero_ne_one
        (1 : Matrix (SiteConfig p × SiteConfig p) _ ℂ)
      rw [Matrix.mul_one, map_one, Matrix.mul_one, totalParity_mul_self] at h
      exact h.trans (map_one _).symm
  let A := (if t₁ = 0 then twoSiteMajorana0 (p := p) γ else twoSiteMajorana1 γ) *
    (if t₂ = 0 then twoSiteMajorana0 (p := p) δ else twoSiteMajorana1 δ)
  have hconj : twoSiteTotalParity * A * twoSiteTotalParity = A :=
    fermionicTwoSiteLift_fin2_injective (p := p) <| by
      rw [fermionicTwoSiteLift_conj_totalParity, map_mul, lift_twoSiteMajorana_fin2,
        lift_twoSiteMajorana_fin2, show totalParity * (majoranaOp t₁ γ * majoranaOp t₂ δ) *
          totalParity = (totalParity * majoranaOp t₁ γ * totalParity) *
            (totalParity * majoranaOp t₂ δ * totalParity) by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc totalParity totalParity, totalParity_mul_self, Matrix.one_mul],
        totalParity_conj_majoranaOp, totalParity_conj_majoranaOp, neg_mul_neg]
  change A * twoSiteTotalParity = twoSiteTotalParity * A
  conv_lhs => rw [← hconj, Matrix.mul_assoc, Matrix.mul_assoc, hP2sq, Matrix.mul_one]

private lemma starGraph_two_eval (h : Fin 2 → Fin 2 →
    Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ) :
    twoLocalHamiltonian (starGraph 2) h =
      fermionicTwoSiteLift (V := Fin 2) (p := 1) 0 1 fin_two_zero_ne_one (h 0 1) := by
  rw [twoLocalHamiltonian_def]
  exact Finset.sum_eq_single_of_mem
    (f := fun q : {q // q ∈ orientedEdges (starGraph 2)} ↦
      fermionicTwoSiteLift q.1.1 q.1.2 (ne_of_lt ((mem_orientedEdges _).mp q.2).1) (h q.1.1 q.1.2))
    ⟨(0, 1), (mem_orientedEdges (starGraph 2)).mpr ⟨by decide, by simp [starGraph_adj_iff]⟩⟩
    (Finset.mem_attach _ _) fun ⟨⟨a, b⟩, hq⟩ _ hne ↦ by
      have hq' := (mem_orientedEdges (starGraph 2)).mp hq; exfalso; apply hne
      fin_cases a <;> fin_cases b <;> simp [starGraph_adj_iff] at hq' ⊢

private lemma groundStateEnergy_ge_neg_norm_of_isValid {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hvalid : IsValidTwoLocalTerms G h) {M : ℝ} (hM : ‖twoLocalHamiltonian G h‖ ≤ M) :
    -M ≤ groundStateEnergy (twoLocalHamiltonian G h) := by
  obtain ⟨⟨ρ_g, hρ_g, _⟩, _⟩ := exists_isFermionicState_groundState
    (twoLocalHamiltonian_isHermitian hvalid) (commute_twoLocalHamiltonian_totalParity hvalid)
  have hb := re_trace_mul_le_opNorm_mul_schattenNorm_one (twoLocalHamiltonian G h) ρ_g
  rw [schattenNorm_one_of_isDensityMatrix hρ_g.1, mul_one, ← energyExpectation_def] at hb
  linarith [(abs_le.mp (hb.trans hM)).1]

private lemma imag_pair_hermitian_sq_one {n : Type*} [Fintype n] [DecidableEq n]
    {a b : Matrix n n ℂ} (ha : a.IsHermitian) (hb : b.IsHermitian)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hba : b * a = -(a * b))
    (c : ℂ) (hc_conj : star c = -c) (hc2 : c * c = -1) :
    let X : Matrix n n ℂ := c • (a * b); X.IsHermitian ∧ Xᴴ * X = 1 ∧ X * X = 1 := by
  intro X
  have hH : X.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [X]; rw [Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, ha.eq, hb.eq, hba, hc_conj, smul_neg, neg_smul, neg_neg]
  have hsq : X * X = 1 := by
    dsimp only [X]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, Matrix.mul_assoc a,
      ← Matrix.mul_assoc b, hba, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc a,
      ← Matrix.mul_assoc a, ha2, Matrix.one_mul, hb2]; simp
  exact ⟨hH, by rw [hH.eq, hsq], hsq⟩

private lemma posSemidef_one_add_signed_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX_H : X.IsHermitian) (hX_sq : X * X = 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (1 + (s : ℂ) • X).PosSemidef := by
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : (1 + (s : ℂ) • X)ᴴ * (1 + (s : ℂ) • X) = (2 : ℝ) • (1 + (s : ℂ) • X) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hX_H.eq,
      Complex.star_def, Complex.conj_ofReal, add_mul, mul_add, mul_add, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hs2, hX_sq, one_smul]
    ext; simp [Complex.real_smul]; ring
  simpa [smul_smul] using ((hsq ▸ Matrix.posSemidef_conjTranspose_mul_self _ :
    ((2 : ℝ) • (1 + (s : ℂ) • X)).PosSemidef)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- **Formalization Note 2 counterexample 1**: refutes the literal reversed sign in Theorem 11
(L669), Eq. (24) (L725), Corollary 12 (L717), and Corollary 13 (L733, L741, L745) on
`starGraph 2` (`p = 1`). -/
theorem ground_state_approx_literal_sign_counterexample :
    ∃ (h : Fin 2 → Fin 2 → Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ),
      IsValidTwoLocalTerms (starGraph 2) h ∧
      (∀ i j, i < j → (starGraph 2).Adj i j → ‖h i j‖ ≤ 1) ∧
      groundStateEnergy (twoLocalHamiltonian (starGraph 2) h) = -1 ∧
      (∀ σ : Matrix (FockConfig (Fin 2) 1) (FockConfig (Fin 2) 1) ℂ,
        IsFermionicModeProductState σ →
          energyExpectation (twoLocalHamiltonian (starGraph 2) h) σ = 0 ∧
          (groundStateEnergy (twoLocalHamiltonian (starGraph 2) h) -
            energyExpectation (twoLocalHamiltonian (starGraph 2) h) σ) /
            ((starGraph 2).edgeFinset.card : ℝ) = -1) := by
  let h01 := (-Complex.I) • (twoSiteMajorana0 (p := 1) 0 * twoSiteMajorana1 (p := 1) 1)
  let h : Fin 2 → Fin 2 → Matrix (SiteConfig 1 × SiteConfig 1) _ ℂ := fun _ _ ↦ h01
  obtain ⟨hm, hanti⟩ := twoSiteMajorana_props (p := 1)
  obtain ⟨h01_H, h01_u, h01_sq⟩ := imag_pair_hermitian_sq_one (hm 0).1 (hm 1).2.1 (hm 0).2.2.1
    (hm 1).2.2.2 (by simpa using hanti 1 0 1 0 (by decide)) (-Complex.I)
    (by simp [Complex.conj_I]) (by simp [Complex.I_mul_I])
  have hvalid : IsValidTwoLocalTerms (starGraph 2) h := (isValidTwoLocalTerms_iff _ _).mpr
    fun _ _ _ _ ↦ ⟨h01_H, (commute_twoSiteTotalParity_of_pair 0 1 0 1).smul_left (-Complex.I)⟩
  let H := twoLocalHamiltonian (starGraph 2) h
  have hH_eq : H = (-Complex.I) • (majoranaOp (V := Fin 2) (p := 1) 0 0 * majoranaOp 1 1) := by
    change twoLocalHamiltonian (starGraph 2) h = _; rw [starGraph_two_eval]; dsimp only [h, h01]
    rw [map_smul, map_mul, fermionicTwoSiteLift_twoSiteMajorana0,
      fermionicTwoSiteLift_twoSiteMajorana1]
  have hH_sq : H * H = 1 := by
    change twoLocalHamiltonian (starGraph 2) h * twoLocalHamiltonian (starGraph 2) h = 1
    rw [starGraph_two_eval, ← map_mul]; dsimp only [h, h01] at h01_sq ⊢; rw [h01_sq, map_one]
  have hp01 : parityChannel (majoranaOp (V := Fin 2) (p := 1) 0 0 * majoranaOp 1 1) = 0 := by
    have hM := parityChannel_majoranaProd (V := Fin 2) (p := 1) [(0, 0), (1, 1)]
    rw [majoranaProd_cons, majoranaProd_cons, majoranaProd_nil, Matrix.mul_one] at hM
    rw [hM, ite_eq_right_iff.mpr fun h0 ↦ by have := h0 0; simp at this]
  have hH_tr : H.trace = 0 := by
    rw [hH_eq, Matrix.trace_smul, ← trace_parityChannel, hp01, Matrix.trace_zero, smul_zero]
  let ρ₀ := ((4 : ℝ)⁻¹) • ((1 : Matrix (FockConfig (Fin 2) 1) (FockConfig (Fin 2) 1) ℂ) - H)
  have hcard4 : Fintype.card (FockConfig (Fin 2) 1) = 4 := by rw [card_fockConfig]; norm_num
  have hρ₀_ferm : IsFermionicState ρ₀ := ⟨Matrix.isDensityMatrix_iff.mpr ⟨by
      simpa [ρ₀, sub_eq_add_neg, neg_one_smul] using (posSemidef_one_add_signed_unitary
        (twoLocalHamiltonian_isHermitian hvalid) hH_sq (Or.inr rfl)).smul
        (by norm_num : (0 : ℝ) ≤ 4⁻¹),
    by simp [ρ₀, Matrix.trace_sub, Matrix.trace_one, hcard4, hH_tr]⟩, by
    change (((4 : ℝ)⁻¹) • (1 - H)) * totalParity = totalParity * (((4 : ℝ)⁻¹) • (1 - H))
    rw [Matrix.smul_mul, Matrix.mul_smul, ((Commute.one_left totalParity).sub_left
      (commute_twoLocalHamiltonian_totalParity hvalid)).eq]⟩
  have hEρ₀ : energyExpectation H ρ₀ = -1 := by
    rw [energyExpectation_def, show H * ρ₀ = ((4 : ℝ)⁻¹) • (H - 1) by
        dsimp only [ρ₀]; rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hH_sq],
      Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, hH_tr, hcard4]; norm_num
  have hE_gs : groundStateEnergy H = -1 := le_antisymm
    ((groundStateEnergy_le_energyExpectation H hρ₀_ferm).trans_eq hEρ₀)
    (groundStateEnergy_ge_neg_norm_of_isValid hvalid (l2_opNorm_of_unitary
      (by rw [(twoLocalHamiltonian_isHermitian hvalid).eq, hH_sq])).le)
  refine ⟨h, hvalid, fun _ _ _ _ ↦ (l2_opNorm_of_unitary h01_u).le, hE_gs, fun σ hσ ↦ ?_⟩
  have hEσ : energyExpectation H σ = 0 := by
    rw [energyExpectation_def, hH_eq, Matrix.smul_mul, Matrix.trace_smul, ← hσ.isTotallyEven,
      Matrix.trace_mul_comm, trace_parityChannel_mul, hp01, Matrix.mul_zero, Matrix.trace_zero,
      smul_zero, Complex.zero_re]
  exact ⟨hEσ, by rw [hE_gs, hEσ, starGraph_edgeFinset_card]; norm_num⟩

/-- **Formalization Note 2 counterexample 2**: refutes the `argmin` inequality step (L694) on
`starGraph 2` (`p = 1`). -/
theorem argmin_step_literal_sign_counterexample :
    ∃ (h : Fin 2 → Fin 2 → Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ)
      (ρ σ₁ σ₂ ω : Matrix (FockConfig (Fin 2) 1) (FockConfig (Fin 2) 1) ℂ),
      IsValidTwoLocalTerms (starGraph 2) h ∧
      (∀ i j, i < j → (starGraph 2).Adj i j → ‖h i j‖ ≤ 1) ∧
      IsFermionicState ρ ∧ energyExpectation (twoLocalHamiltonian (starGraph 2) h) ρ =
        groundStateEnergy (twoLocalHamiltonian (starGraph 2) h) ∧
      IsFermionicModeProductState σ₁ ∧ IsFermionicModeProductState σ₂ ∧
      ω = (1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • σ₂ ∧
      energyExpectation (twoLocalHamiltonian (starGraph 2) h) σ₁ ≤
        energyExpectation (twoLocalHamiltonian (starGraph 2) h) σ₂ ∧
      energyExpectation (twoLocalHamiltonian (starGraph 2) h) ρ -
        energyExpectation (twoLocalHamiltonian (starGraph 2) h) σ₁ >
      energyExpectation (twoLocalHamiltonian (starGraph 2) h) ρ -
        energyExpectation (twoLocalHamiltonian (starGraph 2) h) ω := by
  let P0 := (-Complex.I) • (twoSiteMajorana0 (p := 1) 0 * twoSiteMajorana0 1)
  let h01 : Matrix (SiteConfig 1 × SiteConfig 1) _ ℂ := (1 / 2 : ℝ) • P0
  let h : Fin 2 → Fin 2 → Matrix (SiteConfig 1 × SiteConfig 1) _ ℂ := fun _ _ ↦ h01
  obtain ⟨hm, hanti⟩ := twoSiteMajorana_props (p := 1)
  obtain ⟨hP0_H, hP0_u, hP0_sq⟩ := imag_pair_hermitian_sq_one (hm 0).1 (hm 1).1 (hm 0).2.2.1
    (hm 1).2.2.1 (by simpa using hanti 0 0 1 0 (by decide)) (-Complex.I)
    (by simp [Complex.conj_I]) (by simp [Complex.I_mul_I])
  have hvalid : IsValidTwoLocalTerms (starGraph 2) h := (isValidTwoLocalTerms_iff _ _).mpr
    fun _ _ _ _ ↦ ⟨by change h01ᴴ = h01; rw [Matrix.conjTranspose_smul, hP0_H.eq]; rfl,
      ((commute_twoSiteTotalParity_of_pair 0 0 0 1).smul_left (-Complex.I)).smul_left
        ((1 / 2 : ℝ) : ℂ)⟩
  let H := twoLocalHamiltonian (starGraph 2) h
  let L : Matrix (FockConfig (Fin 2) 1) _ ℂ := (-Complex.I) • (majoranaOp 0 0 * majoranaOp 0 1)
  have hL : L = fermionicTwoSiteLift (V := Fin 2) (p := 1) 0 1 fin_two_zero_ne_one P0 := by
    dsimp only [L, P0]; rw [map_smul, map_mul, fermionicTwoSiteLift_twoSiteMajorana0,
      fermionicTwoSiteLift_twoSiteMajorana0]
  have hH_eq : H = (1 / 2 : ℝ) • L := by
    change twoLocalHamiltonian (starGraph 2) h = _; rw [starGraph_two_eval]; dsimp only [h, h01]
    rw [show ((1 / 2 : ℝ) • P0) = ((1 / 2 : ℝ) : ℂ) • P0 from by ext; simp [Complex.real_smul],
      map_smul, ← hL]; ext; simp [Complex.real_smul]
  have hH_norm_half : ‖H‖ ≤ (1 / 2 : ℝ) := by
    rw [hH_eq, hL, norm_smul, Real.norm_of_nonneg (by norm_num), l2_opNorm_of_unitary (by
      rw [← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
        hP0_u, map_one]), mul_one]
  let A : Matrix (SiteConfig 1) (SiteConfig 1) ℂ :=
    (-Complex.I) • (singleSiteMajorana (p := 1) 0 * singleSiteMajorana 1)
  have hL_pi : L = Matrix.piKronecker fun l : Fin 2 ↦ if l = 0 then A else 1 := by
    dsimp only [L, A]; rw [majoranaOp_pair_piKronecker]; ext x y
    simp [Matrix.piKronecker_apply, Fin.prod_univ_two, show (1 : Fin 2) ≠ 0 by decide]; ring
  have hL_sq : L * L = 1 := by rw [hL, ← map_mul, hP0_sq, map_one]
  have hL_H : L.IsHermitian := by
    rw [hL, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star,
      Matrix.star_eq_conjTranspose, hP0_H.eq]
  have hL_tr : L.trace = 0 := by
    have h2 : (2 : ℂ) * (majoranaOp (V := Fin 2) (p := 1) 0 0 * majoranaOp 0 1).trace = 0 := by
      rw [two_mul]; refine add_eq_zero_iff_eq_neg.mpr ?_
      conv_lhs => rw [Matrix.trace_mul_comm, eq_neg_of_add_eq_zero_right
        (majoranaOp_anticommute (V := Fin 2) (p := 1) (by decide)), Matrix.trace_neg]
    dsimp only [L]; rw [Matrix.trace_smul, (mul_eq_zero.mp h2).resolve_left two_ne_zero, smul_zero]
  have hcard4 : Fintype.card (FockConfig (Fin 2) 1) = 4 := by rw [card_fockConfig]; norm_num
  have hcard2 : Fintype.card (SiteConfig 1) = 2 := by simp [Fintype.card_pi]
  have hA_tr : A.trace = 0 := by
    have h0 := hL_tr; rw [hL_pi, Matrix.trace_piKronecker, Fin.prod_univ_two] at h0
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Matrix.trace_one, hcard2] at h0
    exact (mul_eq_zero.mp h0).resolve_right (by norm_num)
  let f0 : SiteConfig 1 := fun _ ↦ false
  have hA_herm : A.IsHermitian := by
    ext a b; simpa [hL_pi, Matrix.piKronecker_apply, Fin.prod_univ_two, show (1 : Fin 2) ≠ 0 by
      decide, Matrix.one_apply] using congrFun (congrFun hL_H.eq (fun i ↦ if i = 0 then a else f0))
      (fun i ↦ if i = 0 then b else f0)
  have hA_sq : A * A = 1 := by
    have hL2 : Matrix.piKronecker (fun l : Fin 2 ↦ if l = 0 then A * A else 1) = 1 := by
      have hm := hL_sq; rw [hL_pi, Matrix.piKronecker_mul] at hm
      convert hm using 2; ext l a b; split_ifs <;> simp
    ext a b; simpa [Matrix.piKronecker_apply, Fin.prod_univ_two, show (1 : Fin 2) ≠ 0 by decide,
      Matrix.one_apply, show ((fun i : Fin 2 ↦ if i = 0 then a else f0) =
        fun i ↦ if i = 0 then b else f0) ↔ a = b from
        ⟨fun heq ↦ by simpa using congrFun heq 0, fun hab ↦ by subst hab; rfl⟩] using
      congrFun (congrFun hL2 (fun i ↦ if i = 0 then a else f0)) (fun i ↦ if i = 0 then b else f0)
  let mkState (s : ℝ) : Matrix (FockConfig (Fin 2) 1) (FockConfig (Fin 2) 1) ℂ :=
    ((4 : ℝ)⁻¹ : ℂ) • (1 + (s : ℂ) • L)
  have hmk_prod (s : ℝ) (hs : s = 1 ∨ s = -1) : IsFermionicModeProductState (mkState s) := by
    let π : Fin 2 → Matrix (SiteConfig 1) (SiteConfig 1) ℂ := fun i ↦ if i = 0 then
      (1 / 2 : ℝ) • ((1 : Matrix (SiteConfig 1) _ ℂ) + (s : ℂ) • A) else (1 / 2 : ℝ) • 1
    have hπ_eq : Matrix.piKronecker π = mkState s := by
      dsimp only [mkState]; rw [hL_pi]; ext x y; simp only [π, Matrix.piKronecker_apply,
        Fin.prod_univ_two, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]
      by_cases h1 : x 1 = y 1
      · by_cases h0 : x 0 = y 0 <;> simp [h1, h0, show (x = y) ↔ (x 0 = y 0) from
          ⟨fun h ↦ by rw [h], fun h0 ↦ funext fun i ↦ by fin_cases i <;> assumption⟩] <;> ring
      · simp [h1, show x ≠ y from fun h ↦ h1 (congrFun h 1)]
    have hπ_dm : ∀ i : Fin 2, (π i).IsDensityMatrix := fun i ↦ by
      fin_cases i
      · exact Matrix.isDensityMatrix_iff.mpr ⟨(posSemidef_one_add_signed_unitary hA_herm hA_sq
          hs).smul (by norm_num), by simp [π, Matrix.trace_smul, Matrix.trace_add, hA_tr, hcard2]⟩
      · exact Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one.smul (by norm_num),
          by simp [π, Matrix.trace_smul, hcard2]⟩
    have hL_even : parityChannel L = L := by
      have hm := parityChannel_majoranaProd (V := Fin 2) (p := 1) [(0, 0), (0, 1)]
      rw [majoranaProd_cons, majoranaProd_cons, majoranaProd_nil, Matrix.mul_one] at hm
      dsimp only [L]; rw [parityChannel_smul]; simpa [show ∀ j : Fin 2, Even ([(0,
        (0 : Fin (2 * 1))), (0, 1)].filter fun a ↦ decide (a.1 = j)).length from fun j ↦ by
        fin_cases j <;> decide] using congrArg ((-Complex.I) • ·) hm
    have hprod := parityChannel_piKronecker_isFermionicModeProductState hπ_dm
    rwa [hπ_eq, parityChannel_smul, parityChannel_add, parityChannel_smul,
      parityChannel_one_local, hL_even] at hprod
  have hE (s : ℝ) : energyExpectation H (mkState s) = s / 2 := by
    have hmul : (1 / 2 : ℝ) • L * mkState s = ((8 : ℝ)⁻¹ : ℂ) • (L + (s : ℂ) • 1) := by
      dsimp only [mkState]; rw [show (1 / 2 : ℝ) • L = ((1 / 2 : ℝ) : ℂ) • L from by
        ext; simp [Complex.real_smul], Matrix.smul_mul, Matrix.mul_smul, mul_add, Matrix.mul_one,
        Matrix.mul_smul, hL_sq, smul_smul]; norm_num
    rw [energyExpectation_def, hH_eq, hmul, Matrix.trace_smul, Matrix.trace_add, hL_tr, zero_add,
      Matrix.trace_smul, Matrix.trace_one, hcard4]; simp; ring
  have hE_gs : groundStateEnergy H = -1 / 2 := le_antisymm
    ((groundStateEnergy_le_energyExpectation H
      (hmk_prod (-1) (Or.inr rfl)).isFermionicState).trans_eq (by simpa using hE (-1)))
    ((by norm_num : (-1 / 2 : ℝ) = -(1 / 2)) ▸
      groundStateEnergy_ge_neg_norm_of_isValid hvalid hH_norm_half)
  refine ⟨h, mkState (-1), mkState (-1), mkState 1,
    (1 / 2 : ℝ) • mkState (-1) + (1 / 2 : ℝ) • mkState 1, hvalid, fun _ _ _ _ ↦ by
      change ‖(1 / 2 : ℝ) • P0‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), l2_opNorm_of_unitary hP0_u]; norm_num,
    (hmk_prod (-1) (Or.inr rfl)).isFermionicState, (hE (-1)).trans (by linarith [hE_gs]),
    hmk_prod (-1) (Or.inr rfl), hmk_prod 1 (Or.inl rfl), rfl, by rw [hE, hE]; norm_num, by
      rw [energyExpectation_add_right, energyExpectation_smul_right, energyExpectation_smul_right,
        hE (-1), hE 1]; norm_num⟩

end StatementDiscrepancyCounterexamples

/-! ### Section 3: Corollary 13 Part 1 (`c`-Regular Graphs) -/

section RegularGraphs

private lemma rpow_dist_le_of_log_two_pow (p : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((Fintype.card (SiteConfig p) : ℝ) ^ 2 * Real.log (Fintype.card (SiteConfig p)) / r) ^
        ((1 : ℝ) / 3) ≤ ((2 : ℝ) ^ (2 * p) * (p : ℝ) / r) ^ ((1 : ℝ) / 3) := by
  have hcard : (Fintype.card (SiteConfig p) : ℝ) = (2 : ℝ) ^ p := by rw [Fintype.card_pi]; simp
  refine Real.rpow_le_rpow (div_nonneg (mul_nonneg (sq_nonneg _) (by
    rw [hcard]; exact Real.log_nonneg (one_le_pow₀ (by norm_num)))) hr)
    (div_le_div_of_nonneg_right ?_ hr) (by norm_num)
  rw [hcard, show ((2 : ℝ) ^ p) ^ 2 = (2 : ℝ) ^ (2 * p) by rw [← pow_mul, mul_comm],
    Real.log_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg p)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])) (by positivity)

/-- **Corollary 13 part 1 (`c`-regular graphs)**: for any `c`-regular simple graph `G`
(`0 < c`, nonempty vertex set) and valid two-local fermionic Hamiltonian `H` with `‖h i j‖ ≤ 1`,
`modeProductEnergyError G H ≤ 2^(4p) / (8 √c) + 12 (2^(2p) * p / c)^(1/3)`. -/
theorem fermionic_ground_state_regular {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {p c : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree c)
    (hc : 0 < c)
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (hvalid : IsValidTwoLocalTerms G h) (hnorm : ∀ i j, i < j → G.Adj i j → ‖h i j‖ ≤ 1) :
    (∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ ∧
      0 ≤ (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ∧
      (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ≤
        (2 : ℝ) ^ (4 * p) / (8 * Real.sqrt (c : ℝ)) +
          12 * ((2 : ℝ) ^ (2 * p) * (p : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / 3)) ∧
    0 ≤ modeProductEnergyError G (twoLocalHamiltonian G h) ∧
    modeProductEnergyError G (twoLocalHamiltonian G h) ≤
      (2 : ℝ) ^ (4 * p) / (8 * Real.sqrt (c : ℝ)) +
        12 * ((2 : ℝ) ^ (2 * p) * (p : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / 3) := by
  obtain ⟨σ, hσ, hnn, hle⟩ := fermionic_ground_state_approx_of_bounds G h hvalid zero_le_one hnorm
    (fun _ hρ ↦ fermionic_monogamy_regular G hreg hc hρ) fun ρ hρ ↦
      let ⟨τ, hτ_sep, hτ_le⟩ := distinguishable_psa_regular G hreg hρ
      ⟨τ, hτ_sep, hτ_le.trans
        (mul_le_mul_of_nonneg_left (rpow_dist_le_of_log_two_pow p (Nat.cast_nonneg c))
          (by norm_num))⟩
  rw [one_mul] at hle
  exact ⟨⟨σ, hσ, hnn, hle⟩, modeProductEnergyError_nonneg G _,
    modeProductEnergyError_le_of_exists G ⟨σ, hσ, hle⟩⟩

end RegularGraphs

/-! ### Section 4: Corollary 13 Part 2 (`D`-Dimensional Spinless Fermi–Hubbard Model) -/

section SpinlessFermiHubbard

/-- `D`-dimensional periodic hypercubic lattice graph on `Lex (Fin D → Fin L)` (`[NeZero L]`):
for `L ≥ 2`, two vertices are adjacent iff they differ by `±1 (mod L)` in one coordinate;
when `L ≤ 1` (`1 = 0` in `Fin L`), there are no edges so `Adj` stays irreflexive. -/
def periodicGridGraph (D L : ℕ) [NeZero L] : SimpleGraph (Lex (Fin D → Fin L)) where
  Adj u v := u ≠ v ∧ ∃ k : Fin D, (∀ j, j ≠ k → ofLex u j = ofLex v j) ∧
    (ofLex v k = ofLex u k + 1 ∨ ofLex u k = ofLex v k + 1)
  symm := ⟨fun _ _ ⟨hne, k, hjk, hstep⟩ ↦ ⟨hne.symm, k, fun j hj ↦ (hjk j hj).symm, hstep.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `periodicGridGraph`. -/
instance instDecidableRelPeriodicGridGraphAdj (D L : ℕ) [NeZero L] :
    DecidableRel (periodicGridGraph D L).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ k : Fin D,
    (∀ j, j ≠ k → ofLex u j = ofLex v j) ∧
    (ofLex v k = ofLex u k + 1 ∨ ofLex u k = ofLex v k + 1)))

private def gridNeighbor {D L : ℕ} [NeZero L] (u : Lex (Fin D → Fin L)) (k : Fin D) (b : Bool) :
    Lex (Fin D → Fin L) :=
  toLex (Function.update (ofLex u) k (ofLex u k + if b then (1 : Fin L) else -1))

private lemma gridNeighbor_props {D L : ℕ} [NeZero L] (hL : 3 ≤ L) (u : Lex (Fin D → Fin L)) :
    Function.Injective (fun p : Fin D × Bool ↦ gridNeighbor u p.1 p.2) ∧
    ∀ v : Lex (Fin D → Fin L),
      (∃ p : Fin D × Bool, gridNeighbor u p.1 p.2 = v) ↔ (periodicGridGraph D L).Adj u v := by
  have hv1 : ((1 : Fin L) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h10 : (1 : Fin L) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [hv1, Fin.val_zero] at hv; omega
  have h1m : (1 : Fin L) ≠ -1 := fun h ↦ by
    have := congrArg Fin.val ((congrArg (1 + ·) h).trans (add_neg_cancel 1))
    rw [Fin.val_add, hv1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
  have hnz : ∀ b : Bool, (if b then (1 : Fin L) else -1) ≠ 0 :=
    Bool.forall_bool.mpr ⟨fun h ↦ h10 (neg_eq_zero.mp h), h10⟩
  refine ⟨fun ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq ↦ ?_, fun v ↦ ⟨?_, ?_⟩⟩
  · have hfun := congrArg ofLex heq
    by_cases hk : k₁ = k₂
    · subst hk; have hv := add_left_cancel (show ofLex u k₁ + (if b₁ then (1 : Fin L) else -1) =
        ofLex u k₁ + (if b₂ then 1 else -1) by simpa [gridNeighbor] using congrFun hfun k₁)
      cases b₁ <;> cases b₂ <;> simp_all [h1m.symm]
    · exact absurd (add_left_cancel (show ofLex u k₁ + (if b₁ then (1 : Fin L) else -1) =
        ofLex u k₁ + 0 by simpa [gridNeighbor, hk] using congrFun hfun k₁)) (hnz b₁)
  · rintro ⟨⟨k, b⟩, rfl⟩
    exact ⟨fun hne ↦ hnz b (add_left_cancel (show ofLex u k + (if b then (1 : Fin L) else -1) =
        ofLex u k + 0 by simpa [gridNeighbor] using (congrFun (congrArg ofLex hne) k).symm)),
      k, fun j hj ↦ by simp [gridNeighbor, hj],
      by cases b <;> [right; left] <;> simp [gridNeighbor]⟩
  · rintro ⟨_, k, hjk, h | h⟩ <;> [refine ⟨(k, true), ?_⟩; refine ⟨(k, false), ?_⟩] <;>
      exact ofLex.injective
        (funext fun j ↦ by by_cases h' : j = k <;> simp [gridNeighbor, h', hjk, h])

/-- For `L ≥ 3`, `periodicGridGraph D L` is `(2 * D)`-regular. -/
theorem periodicGridGraph_isRegularOfDegree (D L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (periodicGridGraph D L).IsRegularOfDegree (2 * D) := fun u ↦ by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨hinj, hiff⟩ := gridNeighbor_props hL u
  rw [← show (Finset.univ : Finset (Fin D × Bool)).image (fun p ↦ gridNeighbor u p.1 p.2) =
      (periodicGridGraph D L).neighborFinset u from
      Finset.ext fun v ↦ by simpa [SimpleGraph.mem_neighborFinset] using hiff v,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Literal Eq. (26) Hamiltonian of the `D`-dimensional periodic spinless Fermi–Hubbard model:
`H = ∑_i ∑_k [ t (f_i† f_{i + e_k} + f_i† f_{i - e_k}) + U (n_i n_{i + e_k} + n_i n_{i - e_k}) ]`,
with `n_i = f_i† f_i`. -/
def spinlessFermiHubbardHamiltonian (D L : ℕ) [NeZero L] (t U : ℝ) :
    Matrix (FockConfig (Lex (Fin D → Fin L)) 1) (FockConfig (Lex (Fin D → Fin L)) 1) ℂ :=
  ∑ i : Lex (Fin D → Fin L), ∑ k : Fin D,
    let iPlus : Lex (Fin D → Fin L) := toLex (Function.update (ofLex i) k (ofLex i k + 1))
    let iMinus : Lex (Fin D → Fin L) := toLex (Function.update (ofLex i) k (ofLex i k - 1))
    let nOp := fun j ↦ fermionCreate j (0 : Fin 1) * fermionAnnihilate j (0 : Fin 1)
    (t : ℂ) • (fermionCreate i 0 * fermionAnnihilate iPlus 0 +
        fermionCreate i 0 * fermionAnnihilate iMinus 0) +
      (U : ℂ) • (nOp i * nOp iPlus + nOp i * nOp iMinus)

private lemma fermionAnnihilate_eq_even_odd {V : Type*} [Fintype V] [LinearOrder V] (i : V) :
    fermionAnnihilate (V := V) (p := 1) i 0 = (1 / 2 : ℂ) •
      (majoranaOp i (evenMajoranaIdx 0) + Complex.I • majoranaOp i (oddMajoranaIdx 0)) := by
  rw [eq_sub_of_add_eq' (majoranaOp_even_eq_create_add_annihilate (V := V) i (0 : Fin 1)).symm,
    fermionCreate_eq]; ext; simp; ring

private lemma evenMajoranaIdx_zero_ne_odd :
    evenMajoranaIdx (p := 1) 0 ≠ oddMajoranaIdx (p := 1) 0 := fun heq ↦ by
  let f := fermionAnnihilate (V := Fin 2) (p := 1) 0 0
  have hf_eq : f = ((1 + Complex.I) / 2 : ℂ) •
      majoranaOp (V := Fin 2) (p := 1) 0 (evenMajoranaIdx 0) := by
    dsimp only [f]; rw [fermionAnnihilate_eq_even_odd, congrArg (majoranaOp 0) heq.symm]
    ext; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hf2 : f * f = 0 := (smul_eq_zero.mp (show (2 : ℂ) • (f * f) = 0 by
    rw [two_smul]; exact fermionAnnihilate_anticommute 0 0 0 0)).resolve_left two_ne_zero
  rw [hf_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, majoranaOp_mul_self (V := Fin 2) 0
    (evenMajoranaIdx 0), show ((1 + Complex.I) / 2) * ((1 + Complex.I) / 2) = Complex.I / 2 by
      rw [div_mul_div_comm]; ring_nf; simp [Complex.I_sq]] at hf2
  simpa using congrFun (congrFun hf2 (fun _ _ ↦ false)) (fun _ _ ↦ false)

private lemma number_eq_even_odd {V : Type*} [Fintype V] [LinearOrder V] (i : V) :
    fermionCreate (V := V) (p := 1) i 0 * fermionAnnihilate i 0 = (1 / 2 : ℂ) •
      (1 + Complex.I • (majoranaOp i (evenMajoranaIdx 0) * majoranaOp i (oddMajoranaIdx 0))) := by
  let e := evenMajoranaIdx (p := 1) 0; let o := oddMajoranaIdx (p := 1) 0
  have heo : majoranaOp (V := V) (p := 1) i o * majoranaOp i e =
      -(majoranaOp i e * majoranaOp i o) := eq_neg_of_add_eq_zero_right
    (majoranaOp_anticommute (V := V) (p := 1) fun h ↦ evenMajoranaIdx_zero_ne_odd (Prod.mk.inj h).2)
  rw [fermionCreate_eq, fermionAnnihilate_eq_even_odd]
  change ((1 / 2 : ℂ) • (majoranaOp i e - Complex.I • majoranaOp i o)) *
      ((1 / 2 : ℂ) • (majoranaOp i e + Complex.I • majoranaOp i o)) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, majoranaOp_mul_self, Complex.I_mul_I]
  rw [heo, smul_neg]; ext; simp; ring

private def twoSiteSpinlessHopping :
    Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ :=
  (Complex.I / 2) •
    (twoSiteMajorana0 (p := 1) (evenMajoranaIdx 0) * twoSiteMajorana1 (p := 1) (oddMajoranaIdx 0) -
      twoSiteMajorana0 (p := 1) (oddMajoranaIdx 0) * twoSiteMajorana1 (p := 1) (evenMajoranaIdx 0))

private def twoSiteSpinlessNumberProd :
    Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ :=
  (1 / 4 : ℂ) • ((1 + Complex.I • (twoSiteMajorana0 (p := 1) (evenMajoranaIdx 0) *
      twoSiteMajorana0 (p := 1) (oddMajoranaIdx 0))) *
    (1 + Complex.I • (twoSiteMajorana1 (p := 1) (evenMajoranaIdx 0) *
      twoSiteMajorana1 (p := 1) (oddMajoranaIdx 0))))

private def twoSiteSpinlessHubbardEdge (t U : ℝ) :
    Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ :=
  (t : ℂ) • twoSiteSpinlessHopping + (2 * U : ℂ) • twoSiteSpinlessNumberProd

private lemma lift_hopping {V : Type*} [Fintype V] [LinearOrder V] {i j : V} (hij : i ≠ j) :
    fermionicTwoSiteLift i j hij twoSiteSpinlessHopping =
      fermionCreate (V := V) (p := 1) i 0 * fermionAnnihilate j 0 +
        fermionCreate (V := V) (p := 1) j 0 * fermionAnnihilate i 0 := by
  let e := evenMajoranaIdx (p := 1) 0; let o := oddMajoranaIdx (p := 1) 0
  have hanti (γ δ : Fin 2) : majoranaOp (V := V) (p := 1) j γ * majoranaOp i δ =
      -(majoranaOp i δ * majoranaOp j γ) := eq_neg_of_add_eq_zero_right
    (majoranaOp_anticommute (V := V) (p := 1) (fun h ↦ hij (Prod.mk.inj h).1))
  rw [twoSiteSpinlessHopping, map_smul, map_sub, map_mul, map_mul,
    fermionicTwoSiteLift_twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana1,
    fermionicTwoSiteLift_twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana1,
    fermionCreate_eq, fermionAnnihilate_eq_even_odd, fermionCreate_eq,
    fermionAnnihilate_eq_even_odd, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sub_mul, sub_mul, mul_add, mul_add, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  rw [hanti e e, hanti e o, hanti o e, hanti o o]; ext; simp; ring

private lemma lift_numberProd {V : Type*} [Fintype V] [LinearOrder V] {i j : V} (hij : i ≠ j) :
    fermionicTwoSiteLift i j hij twoSiteSpinlessNumberProd =
      (fermionCreate (V := V) (p := 1) i 0 * fermionAnnihilate i 0) *
        (fermionCreate (V := V) (p := 1) j 0 * fermionAnnihilate j 0) := by
  rw [number_eq_even_odd i, number_eq_even_odd j]; dsimp only [twoSiteSpinlessNumberProd]
  rw [map_smul, map_mul, map_add, map_add, map_one, map_smul, map_smul, map_mul, map_mul,
    fermionicTwoSiteLift_twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana0,
    fermionicTwoSiteLift_twoSiteMajorana1, fermionicTwoSiteLift_twoSiteMajorana1,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num

private lemma fermionNumber_comm {V : Type*} [Fintype V] [LinearOrder V] {u v : V} (huv : u ≠ v) :
    (fermionCreate (V := V) (p := 1) u 0 * fermionAnnihilate u 0) *
        (fermionCreate (V := V) (p := 1) v 0 * fermionAnnihilate v 0) =
      (fermionCreate (V := V) (p := 1) v 0 * fermionAnnihilate v 0) *
        (fermionCreate (V := V) (p := 1) u 0 * fermionAnnihilate u 0) := by
  rw [number_eq_even_odd u, number_eq_even_odd v]
  let e := evenMajoranaIdx (p := 1) 0; let o := oddMajoranaIdx (p := 1) 0
  have hcomm (γ δ : Fin 2) : majoranaOp (V := V) (p := 1) u γ * majoranaOp v δ =
      -(majoranaOp v δ * majoranaOp u γ) := eq_neg_of_add_eq_zero_right
    (majoranaOp_anticommute (V := V) (p := 1) (fun h ↦ huv (Prod.mk.inj h).1.symm))
  have hswap (γ : Fin 2) : majoranaOp (V := V) (p := 1) u γ * (majoranaOp v e * majoranaOp v o) =
      (majoranaOp v e * majoranaOp v o) * majoranaOp u γ := by
    rw [← Matrix.mul_assoc, hcomm, Matrix.neg_mul, Matrix.mul_assoc, hcomm, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc]
  have hP : Commute (majoranaOp (V := V) (p := 1) u e * majoranaOp u o)
      (majoranaOp v e * majoranaOp v o) := by
    change _ * _ = _ * _; rw [Matrix.mul_assoc, hswap o, ← Matrix.mul_assoc, hswap e,
      Matrix.mul_assoc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
  exact ((Commute.one_right _).add_right ((Commute.one_left _).add_left
    ((hP.smul_left Complex.I).smul_right Complex.I))).eq

private lemma twoSiteSpinless_edge_eq_gen {V : Type*} (iF : Fintype V) (hLO : LinearOrder V)
    (iFL : Fintype (FockConfig V 1)) (u v : V) (huv : u < v) (t U : ℝ) :
    let hne : u ≠ v := ne_of_lt huv; let c := fun j ↦ @fermionCreate V iF hLO 1 j 0
    let a := fun j ↦ @fermionAnnihilate V iF hLO 1 j 0
    let mul := @HMul.hMul (Matrix (FockConfig V 1) (FockConfig V 1) ℂ) _ _
      (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ ℂ iFL _ _)
    let nOp := fun j ↦ mul (c j) (a j)
    ((t : ℂ) • mul (c u) (a v) + (U : ℂ) • mul (nOp u) (nOp v)) +
      ((t : ℂ) • mul (c v) (a u) + (U : ℂ) • mul (nOp v) (nOp u)) =
      @fermionicTwoSiteLift V iF hLO 1 u v hne (twoSiteSpinlessHubbardEdge t U) := by
  let _ := iF; let _ := hLO
  cases Subsingleton.elim iFL (@Pi.instFintype V (fun _ ↦ SiteConfig 1)
    (fun a b ↦ @LinearOrder.toDecidableEq V hLO a b) iF _)
  intro hne c a mul nOp; dsimp only [nOp, mul]
  change ((t : ℂ) • (c u * a v) + (U : ℂ) • ((c u * a u) * (c v * a v))) +
      ((t : ℂ) • (c v * a u) + (U : ℂ) • ((c v * a v) * (c u * a u))) = _
  rw [add_add_add_comm, ← smul_add, ← smul_add, fermionNumber_comm hne.symm,
    show (U : ℂ) • ((c u * a u) * (c v * a v) + (c u * a u) * (c v * a v)) =
      (2 * U : ℂ) • ((c u * a u) * (c v * a v)) by rw [← two_smul ℂ, smul_smul]; congr 1; ring,
    ← lift_hopping hne, ← lift_numberProd hne, twoSiteSpinlessHubbardEdge, map_add, map_smul,
    map_smul]

private lemma spinlessFermiHubbardHamiltonian_eq_twoLocal (D L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (t U : ℝ) : spinlessFermiHubbardHamiltonian D L t U =
      twoLocalHamiltonian (periodicGridGraph D L) (fun _ _ ↦ twoSiteSpinlessHubbardEdge t U) := by
  let V := Lex (Fin D → Fin L)
  let dartTerm : V × V → Matrix (FockConfig V 1) (FockConfig V 1) ℂ := fun q ↦
    (t : ℂ) • (fermionCreate q.1 0 * fermionAnnihilate q.2 0) +
      (U : ℂ) • ((fermionCreate q.1 0 * fermionAnnihilate q.1 0) *
        (fermionCreate q.2 0 * fermionAnnihilate q.2 0))
  have hH_sum : spinlessFermiHubbardHamiltonian D L t U =
      ∑ i : V, ∑ j ∈ (periodicGridGraph D L).neighborFinset i, dartTerm (i, j) := by
    rw [spinlessFermiHubbardHamiltonian]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hinj, hiff⟩ := gridNeighbor_props hL i
    rw [← show (Finset.univ : Finset (Fin D × Bool)).image (fun p ↦ gridNeighbor i p.1 p.2) =
        (periodicGridGraph D L).neighborFinset i from
        Finset.ext fun v ↦ by simpa [SimpleGraph.mem_neighborFinset] using hiff v,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_bool]; dsimp only [dartTerm]
    rw [smul_add, smul_add, add_add_add_comm]
    simp only [gridNeighbor, sub_eq_add_neg, Bool.false_eq_true, ↓reduceIte]
  let darts : Finset (V × V) := (Finset.univ.sigma fun i ↦
    (periodicGridGraph D L).neighborFinset i).map
      ⟨fun x : (i : V) × V ↦ (x.1, x.2), fun x y h ↦ by cases x; cases y; cases h; rfl⟩
  let fwd := orientedEdges (periodicGridGraph D L)
  have hdarts_eq : darts = fwd ∪ fwd.image Prod.swap := by
    ext ⟨u, v⟩; simp only [darts, fwd, Finset.mem_union, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_univ, SimpleGraph.mem_neighborFinset, true_and, Sigma.exists, Finset.mem_image,
      mem_orientedEdges]
    constructor
    · rintro ⟨a', b', hab, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rcases lt_trichotomy a' b' with hlt | rfl | hgt
      exacts [Or.inl ⟨hlt, hab⟩, absurd hab ((periodicGridGraph D L).loopless.irrefl _),
        Or.inr ⟨(b', a'), ⟨hgt, hab.symm⟩, rfl⟩]
    · rintro (⟨_, huv⟩ | ⟨⟨a', b'⟩, ⟨_, hab⟩, h⟩)
      · exact ⟨u, v, huv, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨b', a', hab.symm, rfl⟩
  rw [hH_sum, show (∑ i : V, ∑ j ∈ (periodicGridGraph D L).neighborFinset i, dartTerm (i, j)) =
      ∑ q ∈ darts, dartTerm q by simp only [darts, Finset.sum_map, Finset.sum_sigma']; rfl,
    hdarts_eq, Finset.sum_union (Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      simp only [fwd, Finset.mem_image, mem_orientedEdges] at h1 h2
      obtain ⟨_, hq', rfl⟩ := h2; exact lt_asymm h1.1 hq'.1),
    Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h), ← Finset.sum_add_distrib,
    twoLocalHamiltonian_def, ← Finset.sum_attach fwd]
  exact Finset.sum_congr rfl fun q _ ↦
    twoSiteSpinless_edge_eq_gen _ _ _ q.1.1 q.1.2 ((mem_orientedEdges _).mp q.2).1 t U

private lemma l2_opNorm_triOrth_le {n : Type*} [Fintype n] [DecidableEq n]
    {E B1 B2 X1 X2 X3 : Matrix n n ℂ} {M : ℝ} (hM : 0 ≤ M) (hEH : E.IsHermitian)
    (hB1H : B1.IsHermitian) (hsum : E + B1 + B2 = 1) (hEB1 : E * B1 = 0) (hEB2 : E * B2 = 0)
    (hB12 : B1 * B2 = 0) (hE2 : E * E = E) (hB12' : B1 * B1 = B1) (hB22 : B2 * B2 = B2)
    (hEX1 : E * X1 = X1) (hB1X2 : B1 * X2 = X2) (hB2X3 : B2 * X3 = X3) (hX1E : X1 * E = X1)
    (hX2B1 : X2 * B1 = X2) (hX3B2 : X3 * B2 = X3) (hN1 : ‖X1‖ ≤ M) (hN2 : ‖X2‖ ≤ M)
    (hN3 : ‖X3‖ ≤ M) : ‖X1 + X2 + X3‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  have hcomp (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
      A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x :=
    congrFun (congrArg DFunLike.coe (Matrix.toLpLin_mul_same 2 A B).symm) x
  have horth {P Q A B : Matrix n n ℂ} (hPH : P.IsHermitian) (hPQ : P * Q = 0) (hPA : P * A = A)
      (hQB : Q * B = B) (x y : EuclideanSpace ℂ n) :
      inner ℂ (A.toEuclideanLin x) (B.toEuclideanLin y) = 0 := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hcomp,
      show Aᴴ * B = Aᴴ * (P * Q) * B by calc Aᴴ * B = (P * A)ᴴ * (Q * B) := by rw [hPA, hQB]
        _ = Aᴴ * (P * Q) * B := by rw [Matrix.conjTranspose_mul, hPH.eq]; simp [Matrix.mul_assoc],
      hPQ, Matrix.mul_zero, Matrix.zero_mul, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hpyth {x1 x2 x3 : EuclideanSpace ℂ n} (h12 : inner ℂ x1 x2 = 0)
      (h13 : inner ℂ x1 x3 = 0) (h23 : inner ℂ x2 x3 = 0) :
      ‖x1 + x2 + x3‖ ^ 2 = ‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖x3‖ ^ 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
      rw [inner_add_left (𝕜 := ℂ), h13, h23, add_zero]),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h12]; ring
  let v1 := E.toEuclideanLin v; let v2 := B1.toEuclideanLin v; let v3 := B2.toEuclideanLin v
  have hv_norm : ‖v‖ ^ 2 = ‖v1‖ ^ 2 + ‖v2‖ ^ 2 + ‖v3‖ ^ 2 := (congrArg (‖·‖ ^ 2) (by
    simpa [v1, v2, v3, Matrix.toEuclideanLin, Matrix.toLpLin_one] using
      (congrArg (·.toEuclideanLin v) hsum).symm)).trans <| hpyth (horth hEH hEB1 hE2 hB12' v v)
    (horth hEH hEB2 hE2 hB22 v v) (horth hB1H hB12 hB12' hB22 v v)
  have hw_sq : ‖(X1 + X2 + X3).toEuclideanLin v‖ ^ 2 = ‖X1.toEuclideanLin v1‖ ^ 2 +
      ‖X2.toEuclideanLin v2‖ ^ 2 + ‖X3.toEuclideanLin v3‖ ^ 2 := by
    rw [show (X1 + X2 + X3).toEuclideanLin v = X1.toEuclideanLin v1 + X2.toEuclideanLin v2 +
        X3.toEuclideanLin v3 by simp only [map_add, LinearMap.add_apply, v1, v2, v3, hcomp, hX1E,
          hX2B1, hX3B2]]
    exact hpyth (horth hEH hEB1 hEX1 hB1X2 v1 v2) (horth hEH hEB2 hEX1 hB2X3 v1 v3)
      (horth hB1H hB12 hB1X2 hB2X3 v2 v3)
  have hle (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) (hA : ‖A‖ ≤ M) :
      ‖A.toEuclideanLin x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _)
    ((by simpa [Matrix.toLpLin_apply] using A.l2_opNorm_mulVec x :
      ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
    2).trans_eq (mul_pow _ _ _)
  calc ‖(X1 + X2 + X3).toEuclideanLin v‖ ^ 2 ≤ M ^ 2 * ‖v1‖ ^ 2 + M ^ 2 * ‖v2‖ ^ 2 +
        M ^ 2 * ‖v3‖ ^ 2 := hw_sq ▸ add_le_add (add_le_add (hle X1 v1 hN1) (hle X2 v2 hN2))
          (hle X3 v3 hN3)
    _ = (M * ‖v‖) ^ 2 := by rw [← mul_add, ← mul_add, ← hv_norm]; ring

private lemma fourClifford_hubbard_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {a b c d : Matrix n n ℂ} (haH : a.IsHermitian) (hbH : b.IsHermitian) (hcH : c.IsHermitian)
    (hdH : d.IsHermitian) (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) (hd2 : d * d = 1)
    (hba : b * a = -(a * b)) (hca : c * a = -(a * c)) (hda : d * a = -(a * d))
    (hcb : c * b = -(b * c)) (hdb : d * b = -(b * d)) (hdc : d * c = -(c * d)) (t U : ℝ) :
    let H : Matrix n n ℂ := (Complex.I / 2) • (a * d - b * c)
    let Np : Matrix n n ℂ := (1 / 4 : ℂ) • ((1 + Complex.I • (a * b)) * (1 + Complex.I • (c * d)))
    H.IsHermitian ∧ Np.IsHermitian ∧ ‖(t : ℂ) • H‖ ≤ max |t| |U| ∧
    ‖(t : ℂ) • H + (2 * U : ℂ) • Np - (U / 2 : ℝ) • 1‖ ≤ (3 / 2 : ℝ) * max |t| |U| := by
  intro H Np
  let P0 : Matrix n n ℂ := Complex.I • (a * b); let P1 : Matrix n n ℂ := Complex.I • (c * d)
  let E : Matrix n n ℂ := (1 / 2 : ℂ) • (1 - P0 * P1)
  let Bm : Matrix n n ℂ := (1 / 4 : ℂ) • ((1 - P0) * (1 - P1))
  have hHH : H.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [H]; rw [Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, haH.eq, hbH.eq,
      hcH.eq, hdH.eq, show star (Complex.I / 2) = -(Complex.I / 2) by simp [Complex.conj_I,
        neg_div], neg_smul, ← smul_neg]
    congr 1; change -(d * a - c * b) = a * d - b * c; rw [hda, hcb]; abel
  obtain ⟨hP0H, _, hP0⟩ := imag_pair_hermitian_sq_one haH hbH ha2 hb2 hba Complex.I
    (by simp [Complex.conj_I]) Complex.I_mul_I
  obtain ⟨hP1H, _, hP1⟩ := imag_pair_hermitian_sq_one hcH hdH hc2 hd2 hdc Complex.I
    (by simp [Complex.conj_I]) Complex.I_mul_I
  have hswap2 {x u v : Matrix n n ℂ} (hxu : x * u = -(u * x)) (hxv : x * v = -(v * x)) :
      x * (u * v) = (u * v) * x := by
    rw [← Matrix.mul_assoc, hxu, Matrix.neg_mul, Matrix.mul_assoc, hxv, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  have h01 : P0 * P1 = P1 * P0 := by
    dsimp only [P0, P1]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]; congr 1
    rw [Matrix.mul_assoc, hswap2 (x := b) (by rw [hcb, neg_neg]) (by rw [hdb, neg_neg]),
      ← Matrix.mul_assoc, hswap2 (x := a) (by rw [hca, neg_neg]) (by rw [hda, neg_neg]),
      Matrix.mul_assoc]
  have hpmH (s : ℝ) : ((1 / 4 : ℂ) • ((1 + (s : ℂ) • P0) * (1 + (s : ℂ) • P1))).IsHermitian := by
    have hc {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) : (1 + (s : ℂ) • Q)ᴴ = 1 + (s : ℂ) • Q := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hQ.eq,
        Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hc hP0H, hc hP1H,
      show star (1 / 4 : ℂ) = 1 / 4 by norm_num, ((Commute.one_right _).add_right
        ((Commute.one_left _).add_left ((Commute.smul_left h01 _).smul_right _))).eq]
  have hNpH : Np.IsHermitian := by simpa [Np, P0, P1] using hpmH 1
  have hBmH : Bm.IsHermitian := by simpa [Bm, P0, P1, sub_eq_add_neg] using hpmH (-1)
  have hP01_sq : (P0 * P1) * (P0 * P1) = 1 := by
    rw [Matrix.mul_assoc P0, ← Matrix.mul_assoc P1, ← h01, Matrix.mul_assoc P0, hP1,
      Matrix.mul_one, hP0]
  have hHsq : H * H = E := by
    have hanti_sq {u v : Matrix n n ℂ} (hu : u * u = 1) (hv : v * v = 1)
        (hvu : v * u = -(u * v)) : (u * v) * (u * v) = -1 := by
      rw [Matrix.mul_assoc u, ← Matrix.mul_assoc v, hvu, Matrix.neg_mul, Matrix.mul_neg,
        ← Matrix.mul_assoc u, ← Matrix.mul_assoc u, hu, Matrix.one_mul, hv]
    dsimp only [H, E, P0, P1]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub,
      mul_sub, hanti_sq ha2 hd2 hda, hanti_sq hb2 hc2 hcb, show (a * d) * (b * c) = a * b * (c * d)
        by rw [Matrix.mul_assoc a, ← Matrix.mul_assoc d, hdb, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_assoc b, hdc, Matrix.mul_neg, Matrix.mul_neg, neg_neg, Matrix.mul_assoc],
      show (b * c) * (a * d) = a * b * (c * d) by rw [Matrix.mul_assoc b, ← Matrix.mul_assoc c, hca,
        Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc b, ← Matrix.mul_assoc b, hba,
        Matrix.neg_mul, Matrix.neg_mul, neg_neg]; simp [Matrix.mul_assoc], show (Complex.I / 2) *
        (Complex.I / 2) = (-1 / 4 : ℂ) by rw [div_mul_div_comm, Complex.I_mul_I]; norm_num,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]; ext; simp; ring
  have hHP01 : H * (P0 * P1) = -H := by
    have h1_P01 : (a * d) * (P0 * P1) = b * c := by
      dsimp only [P0, P1]; rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I,
        show (a * d) * ((-1 : ℂ) • ((a * b) * (c * d))) = (-1 : ℂ) • ((a * (d * (a * b))) *
          (c * d)) by rw [Matrix.mul_smul]; simp [Matrix.mul_assoc], hswap2 hda hdb]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc a, ha2, Matrix.one_mul,
        ← Matrix.mul_assoc d, hdc, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc c, hd2,
        Matrix.mul_one, smul_neg, neg_one_smul, neg_neg]
    dsimp only [H]; rw [Matrix.smul_mul, sub_mul, h1_P01, show (b * c) * (P0 * P1) = a * d by
      rw [← h1_P01, Matrix.mul_assoc, hP01_sq, Matrix.mul_one], ← smul_neg, ← neg_sub]
  have hEH : E.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [E]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, hP0H.eq, hP1H.eq, ← h01, show star (1 / 2 : ℂ) = 1 / 2 by norm_num]
  have hsum : E + Np + Bm = 1 := by
    change E + (1 / 4 : ℂ) • ((1 + P0) * (1 + P1)) + Bm = 1
    dsimp only [E, Bm]; rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]; ext; simp; ring
  have hE_prod (s : ℂ) : E * ((1 + s • P0) * (1 + s • P1)) = (1 - s ^ 2) • E := by
    dsimp only [E]; rw [Matrix.smul_mul, show (1 - P0 * P1) * ((1 + s • P0) * (1 + s • P1)) =
        (1 - s ^ 2) • (1 - P0 * P1) by
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        sub_mul, Matrix.mul_assoc]
      rw [show P0 * (P1 * P0) = P1 by rw [← Matrix.mul_assoc, h01, Matrix.mul_assoc, hP0,
          Matrix.mul_one], show P0 * (P1 * P1) = P0 by rw [hP1, Matrix.mul_one],
        show P0 * (P1 * (P0 * P1)) = 1 from by rw [← Matrix.mul_assoc P0, hP01_sq]]
      ext; simp [sq]; ring, smul_comm]
  have hENp : E * Np = 0 := by simpa [Np, P0, P1] using congrArg ((1 / 4 : ℂ) • ·) (hE_prod 1)
  have hEBm : E * Bm = 0 := by
    simpa [Bm, sub_eq_add_neg] using congrArg ((1 / 4 : ℂ) • ·) (hE_prod (-1))
  have hNpBm : Np * Bm = 0 := by
    change ((1 / 4 : ℂ) • ((1 + P0) * (1 + P1))) * ((1 / 4 : ℂ) • ((1 - P0) * (1 - P1))) = 0
    have hc : (1 + P1) * (1 - P0) = (1 - P0) * (1 + P1) := by
      simp only [add_mul, mul_sub, sub_mul, mul_add, one_mul, mul_one, h01]; abel
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (1 + P0), ← Matrix.mul_assoc (1 + P1),
      hc, Matrix.mul_assoc (1 - P0), ← Matrix.mul_assoc (1 + P0), show (1 + P0) * (1 - P0) = 0 by
        rw [add_mul, mul_sub, mul_sub, one_mul, Matrix.one_mul, mul_one, hP0]; abel,
      Matrix.zero_mul, smul_zero, smul_zero]
  have hswap0 {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X * Y = 0) :
      Y * X = 0 := by have h := congrArg Matrix.conjTranspose hXY; rwa [Matrix.conjTranspose_mul,
    hY.eq, hX.eq, Matrix.conjTranspose_zero] at h
  have hidem {P Q R : Matrix n n ℂ} (hs : P + Q + R = 1) (hq : Q * P = 0) (hr : R * P = 0) :
      P * P = P := by have h := congrArg (· * P) hs; rwa [add_mul, add_mul, hq, hr, add_zero,
    add_zero, Matrix.one_mul] at h
  have hE2 := hidem hsum (hswap0 hEH hNpH hENp) (hswap0 hEH hBmH hEBm)
  have hNp2 := hidem (by rw [add_comm E, add_assoc, ← add_assoc] at hsum; exact hsum)
    hENp (hswap0 hNpH hBmH hNpBm)
  have hBm2 := hidem (by rw [add_comm _ Bm, ← add_assoc] at hsum; exact hsum) hEBm hNpBm
  have hproj {P : Matrix n n ℂ} (hPH : P.IsHermitian) (hP2 : P * P = P) : ‖P‖ ≤ 1 := by
    have : ‖P‖ * ‖P‖ ≤ ‖P‖ := by rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hPH.eq, hP2]
    nlinarith [norm_nonneg P]
  have hhop : ‖(t : ℂ) • H‖ ≤ max |t| |U| := by
    have hH1 : ‖H‖ ≤ 1 := by
      have : ‖H‖ * ‖H‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hHH.eq, hHsq]; exact hproj hEH hE2
      nlinarith [norm_nonneg H]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg t) hH1).trans (le_max_left _ _)
  have hHE : H * E = H := by
    dsimp only [E]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_one, hHP01, sub_neg_eq_add,
      ← two_smul ℂ, smul_smul]; norm_num
  have hEH2 : E * H = H := by
    have h := congrArg Matrix.conjTranspose hHE; rwa [Matrix.conjTranspose_mul, hEH.eq, hHH.eq] at h
  let X1 := (t : ℂ) • H - (U / 2 : ℝ) • E; let X2 := ((3 / 2 * U : ℝ) : ℂ) • Np
  let X3 := ((-1 / 2 * U : ℝ) : ℂ) • Bm; let M := (3 / 2 : ℝ) * max |t| |U|
  have hpnorm {P : Matrix n n ℂ} (s : ℝ) (hs : |s| ≤ 3 / 2)
      (hPH : P.IsHermitian) (hP2 : P * P = P) : ‖((s * U : ℝ) : ℂ) • P‖ ≤ M := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact ((mul_le_mul (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) (hproj hPH hP2)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  refine ⟨hHH, hNpH, hhop, (show (t : ℂ) • H + (2 * U : ℂ) • Np - (U / 2 : ℝ) • 1 =
      X1 + X2 + X3 by rw [← hsum]; dsimp only [X1, X2, X3]; ext; simp [Complex.real_smul]; ring) ▸
    l2_opNorm_triOrth_le (by positivity) hEH hNpH hsum hENp hEBm hNpBm hE2 hNp2 hBm2
      (by simp [X1, Matrix.mul_sub, hEH2, hE2]) (by simp [X2, hNp2]) (by simp [X3, hBm2])
      (by simp [X1, Matrix.sub_mul, hHE, hE2]) (by simp [X2, hNp2]) (by simp [X3, hBm2])
      ((norm_sub_le _ _).trans <| by
        have hU : ‖(U / 2 : ℝ) • E‖ ≤ (1 / 2 : ℝ) * max |t| |U| := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two, show |U| / 2 = (1 / 2 : ℝ) * |U| by
            ring]; exact (mul_le_of_le_one_right (by positivity) (hproj hEH hE2)).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        linarith [hhop, hU, show M = max |t| |U| + (1 / 2 : ℝ) * max |t| |U| by dsimp [M]; ring])
      (hpnorm (3 / 2) (by norm_num) hNpH hNp2) (hpnorm (-1 / 2) (by norm_num) hBmH hBm2)⟩

private lemma twoSiteSpinlessNumberProd_even :
    twoSiteParityChannel twoSiteSpinlessNumberProd = twoSiteSpinlessNumberProd := by
  let e := evenMajoranaIdx (p := 1) 0; let o := oddMajoranaIdx (p := 1) 0
  apply fermionicTwoSiteLift_fin2_injective (p := 1)
  rw [← parityChannel_fermionicTwoSiteLift, lift_numberProd fin_two_zero_ne_one,
    number_eq_even_odd (V := Fin 2) 0, number_eq_even_odd (V := Fin 2) 1]
  have hpar (l : List (Fin 2 × Fin 2))
      (hl : ∀ j : Fin 2, Even (l.filter fun a ↦ decide (a.1 = j)).length) :
      parityChannel (majoranaProd (V := Fin 2) (p := 1) l) = majoranaProd l := by
    rw [parityChannel_majoranaProd (V := Fin 2) (p := 1) l]; simp [hl]
  have hexp : ((1 / 2 : ℂ) • (1 + Complex.I •
        (majoranaOp (V := Fin 2) (p := 1) 0 e * majoranaOp 0 o))) *
      ((1 / 2 : ℂ) • (1 + Complex.I • (majoranaOp 1 e * majoranaOp 1 o))) =
      (1 / 4 : ℂ) • (majoranaProd (V := Fin 2) (p := 1) [] + Complex.I •
        majoranaProd [(0, e), (0, o)] + Complex.I • majoranaProd [(1, e), (1, o)] +
        (-1 : ℂ) • majoranaProd [(0, e), (0, o), (1, e), (1, o)]) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]
    congr 1; rw [add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    simp only [majoranaProd_cons, majoranaProd_nil, Matrix.mul_one,
      Matrix.mul_assoc]; ext; simp; ring
  rw [hexp]; simp only [parityChannel_smul, parityChannel_add,
    hpar [] (fun _ ↦ by simp), hpar [(0, e), (0, o)] (fun j ↦ by fin_cases j <;> simp),
    hpar [(1, e), (1, o)] (fun j ↦ by fin_cases j <;> simp),
    hpar [(0, e), (0, o), (1, e), (1, o)] (fun j ↦ by fin_cases j <;> simp)]

private lemma twoSiteSpinlessHubbard_props {V : Type*} [Preorder V] (G : SimpleGraph V) (t U : ℝ) :
    IsValidTwoLocalTerms G (fun _ _ ↦ twoSiteSpinlessHubbardEdge t U) ∧
    twoSiteParityChannel ((2 * U : ℂ) • twoSiteSpinlessNumberProd) =
      (2 * U : ℂ) • twoSiteSpinlessNumberProd ∧
    ‖(t : ℂ) • twoSiteSpinlessHopping‖ ≤ max |t| |U| ∧
    ‖twoSiteSpinlessHubbardEdge t U -
        (U / 2 : ℝ) • (1 : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ)‖ ≤
      (3 / 2 : ℝ) * max |t| |U| := by
  let e := evenMajoranaIdx (p := 1) 0; let o := oddMajoranaIdx (p := 1) 0
  obtain ⟨hm, hanti⟩ := twoSiteMajorana_props (p := 1)
  have hne : e ≠ o := evenMajoranaIdx_zero_ne_odd
  obtain ⟨hhop_H, hnum_H, hb1, hb2⟩ := fourClifford_hubbard_bounds (hm e).1 (hm o).1
    (hm e).2.1 (hm o).2.1 (hm e).2.2.1 (hm o).2.2.1 (hm e).2.2.2 (hm o).2.2.2
    (by simpa using hanti 0 0 o e (by simp [hne.symm])) (by simpa using hanti 1 0 e e (by decide))
    (by simpa using hanti 1 0 o e (by decide)) (by simpa using hanti 1 0 e o (by decide))
    (by simpa using hanti 1 0 o o (by decide)) (by simpa using hanti 1 1 o e (by simp [hne.symm]))
    t U
  refine ⟨(isValidTwoLocalTerms_iff _ _).mpr fun _ _ _ _ ↦ ⟨?_, ?_⟩,
    by rw [twoSiteParityChannel_eq_equiv, map_smul, parityChannel_smul, map_smul,
      ← twoSiteParityChannel_eq_equiv, twoSiteSpinlessNumberProd_even], hb1, hb2⟩
  · change ((t : ℂ) • twoSiteSpinlessHopping + (2 * U : ℂ) • twoSiteSpinlessNumberProd)ᴴ =
      twoSiteSpinlessHubbardEdge t U
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      show twoSiteSpinlessHoppingᴴ = twoSiteSpinlessHopping from hhop_H.eq,
      show twoSiteSpinlessNumberProdᴴ = twoSiteSpinlessNumberProd from hnum_H.eq,
      show star (t : ℂ) = t by simp, show star (2 * U : ℂ) = 2 * U by simp]; rfl
  · let c := commute_twoSiteTotalParity_of_pair (p := 1)
    exact (((c 0 1 e o).sub_left (c 0 1 o e)).smul_left (Complex.I / 2) |>.smul_left
      (t : ℂ)).add_left (((((Commute.one_left _).add_left ((c 0 0 e o).smul_left
        Complex.I)).mul_left ((Commute.one_left _).add_left ((c 1 1 e o).smul_left
        Complex.I))).smul_left (1 / 4 : ℂ)).smul_left (2 * U : ℂ))

/-- **Corollary 13 part 2 (spinless Fermi–Hubbard model on a `D`-dimensional periodic lattice)**:
for `1 ≤ D`, `3 ≤ L`, and arbitrary `t, U : ℝ`,
`modeProductEnergyError (periodicGridGraph D L) (spinlessFermiHubbardHamiltonian D L t U)` lies in
`[0, max |t| |U| * (2^4 / (8 √(2D)) + 12 (2^2 * 1 / (2D))^(1/3))]`. -/
theorem fermionic_ground_state_spinless_fermi_hubbard (D L : ℕ) [NeZero L]
    (hD : 1 ≤ D) (hL : 3 ≤ L) (t U : ℝ) :
    (∃ σ : Matrix (FockConfig (Lex (Fin D → Fin L)) 1) (FockConfig (Lex (Fin D → Fin L)) 1) ℂ,
      IsFermionicModeProductState σ ∧
        0 ≤ (energyExpectation (spinlessFermiHubbardHamiltonian D L t U) σ -
          groundStateEnergy (spinlessFermiHubbardHamiltonian D L t U)) /
            ((periodicGridGraph D L).edgeFinset.card : ℝ) ∧
        (energyExpectation (spinlessFermiHubbardHamiltonian D L t U) σ -
          groundStateEnergy (spinlessFermiHubbardHamiltonian D L t U)) /
            ((periodicGridGraph D L).edgeFinset.card : ℝ) ≤
          max |t| |U| * ((2 : ℝ) ^ (4 * 1) / (8 * Real.sqrt (2 * (D : ℝ))) +
            12 * ((2 : ℝ) ^ (2 * 1) * (1 : ℝ) / (2 * (D : ℝ))) ^ ((1 : ℝ) / 3))) ∧
    0 ≤ modeProductEnergyError (periodicGridGraph D L) (spinlessFermiHubbardHamiltonian D L t U) ∧
    modeProductEnergyError (periodicGridGraph D L) (spinlessFermiHubbardHamiltonian D L t U) ≤
      max |t| |U| * ((2 : ℝ) ^ (4 * 1) / (8 * Real.sqrt (2 * (D : ℝ))) +
        12 * ((2 : ℝ) ^ (2 * 1) * (1 : ℝ) / (2 * (D : ℝ))) ^ ((1 : ℝ) / 3)) := by
  have hreg := periodicGridGraph_isRegularOfDegree D L hL; have hc_pos : 0 < 2 * D := by omega
  have _ : Nonempty (Lex (Fin D → Fin L)) := ⟨toLex (fun _ ↦ ⟨0, NeZero.pos L⟩)⟩
  obtain ⟨hvalid, heven, hhop, hshift⟩ := twoSiteSpinlessHubbard_props (periodicGridGraph D L) t U
  have hM : 0 ≤ max |t| |U| := le_trans (abs_nonneg t) (le_max_left _ _)
  obtain ⟨σ, hσ, hnn, hle⟩ := fermionic_ground_state_approx_of_bounds_split (periodicGridGraph D L)
    (fun _ _ ↦ (t : ℂ) • twoSiteSpinlessHopping) (fun _ _ ↦ (2 * U : ℂ) • twoSiteSpinlessNumberProd)
    (fun _ _ ↦ (U / 2 : ℝ) • (1 : Matrix (SiteConfig 1 × SiteConfig 1) _ ℂ))
    hvalid (fun _ _ _ _ ↦ heven) (fun _ _ _ _ ↦ ⟨U / 2, rfl⟩)
    hM (mul_nonneg (by norm_num) hM) (fun _ _ _ _ ↦ hhop) (fun _ _ _ _ ↦ hshift)
    (fun _ hρ ↦ fermionic_monogamy_regular (periodicGridGraph D L) hreg hc_pos hρ)
    (fun ρ hρ ↦ by
      obtain ⟨τ, hτ_sep, hτ_le⟩ := @distinguishable_psa_regular_eight (Lex (Fin D → Fin L))
        (SiteConfig 1) _ LinearOrder.toDecidableEq _ _ (periodicGridGraph D L) _ (2 * D) hreg ρ hρ
      have hr := rpow_dist_le_of_log_two_pow 1 (Nat.cast_nonneg (2 * D)); rw [Nat.cast_one] at hr
      exact ⟨τ, hτ_sep, hτ_le.trans (mul_le_mul_of_nonneg_left hr (by norm_num))⟩)
  have hH_eq : (fun (_ _ : Lex (Fin D → Fin L)) ↦ (t : ℂ) • twoSiteSpinlessHopping +
      (2 * U : ℂ) • twoSiteSpinlessNumberProd) = fun _ _ ↦ twoSiteSpinlessHubbardEdge t U := rfl
  have hle' := hle.trans_eq (by push_cast; ring :
    max |t| |U| * ((2 : ℝ) ^ (4 * 1) / (8 * Real.sqrt ((2 * D : ℕ) : ℝ))) +
      ((3 / 2 : ℝ) * max |t| |U|) *
        (8 * ((2 : ℝ) ^ (2 * 1) * (1 : ℝ) / ((2 * D : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)) =
      max |t| |U| * ((2 : ℝ) ^ (4 * 1) / (8 * Real.sqrt (2 * (D : ℝ))) +
        12 * ((2 : ℝ) ^ (2 * 1) * (1 : ℝ) / (2 * (D : ℝ))) ^ ((1 : ℝ) / 3)))
  rw [hH_eq, ← spinlessFermiHubbardHamiltonian_eq_twoLocal D L hL t U] at hnn hle'
  have hsub : @Pi.instFintype (Lex (Fin D → Fin L)) (fun _ ↦ SiteConfig 1) (fun a b ↦
      LinearOrder.toDecidableEq a b) (Lex.fintype _) _ = @Pi.instFintype (Lex (Fin D → Fin L))
      (fun _ ↦ SiteConfig 1) (fun a b ↦ instDecidableEqLex _ a b) (Lex.fintype _) _ :=
    Subsingleton.elim _ _
  exact ⟨⟨σ, hσ, hsub ▸ hnn, hsub ▸ hle'⟩,
    modeProductEnergyError_nonneg _ _, modeProductEnergyError_le_of_exists _ ⟨σ, hσ, hsub ▸ hle'⟩⟩

/-- Nonnegative-coupling specialization of `fermionic_ground_state_spinless_fermi_hubbard`. -/
theorem fermionic_ground_state_spinless_fermi_hubbard_nonneg (D L : ℕ) [NeZero L]
    (hD : 1 ≤ D) (hL : 3 ≤ L) {t U : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ U) :
    0 ≤ modeProductEnergyError (periodicGridGraph D L) (spinlessFermiHubbardHamiltonian D L t U) ∧
    modeProductEnergyError (periodicGridGraph D L) (spinlessFermiHubbardHamiltonian D L t U) ≤
      max t U * ((2 : ℝ) ^ (4 * 1) / (8 * Real.sqrt (2 * (D : ℝ))) +
        12 * ((2 : ℝ) ^ (2 * 1) * (1 : ℝ) / (2 * (D : ℝ))) ^ ((1 : ℝ) / 3)) := by
  have h := fermionic_ground_state_spinless_fermi_hubbard D L hD hL t U
  rw [abs_of_nonneg ht, abs_of_nonneg hu] at h; exact ⟨h.2.1, h.2.2⟩

end SpinlessFermiHubbard

/-! ### Section 5: Corollary 13 Part 3 (Star Graphs) -/

section StarGraphs

/-- **Corollary 13 part 3 (star graphs)**: for `N ≥ 2` and any valid two-local fermionic
Hamiltonian `H` on `starGraph N` with `‖h i j‖ ≤ 1`,
`modeProductEnergyError (starGraph N) H ≤ 2^(4p) / (4 √(N - 1)) + 18 (2^(2p) * p / (N - 1))^(1/3)`.
-/
theorem fermionic_ground_state_star {N p : ℕ} (hN : 2 ≤ N)
    (h : Fin N → Fin N → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (hvalid : IsValidTwoLocalTerms (starGraph N) h)
    (hnorm : ∀ i j, i < j → (starGraph N).Adj i j → ‖h i j‖ ≤ 1) :
    (∃ σ : Matrix (FockConfig (Fin N) p) (FockConfig (Fin N) p) ℂ, IsFermionicModeProductState σ ∧
      0 ≤ (energyExpectation (twoLocalHamiltonian (starGraph N) h) σ -
        groundStateEnergy (twoLocalHamiltonian (starGraph N) h)) /
          ((starGraph N).edgeFinset.card : ℝ) ∧
      (energyExpectation (twoLocalHamiltonian (starGraph N) h) σ -
        groundStateEnergy (twoLocalHamiltonian (starGraph N) h)) /
          ((starGraph N).edgeFinset.card : ℝ) ≤
        (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt ((N : ℝ) - 1)) +
          18 * ((2 : ℝ) ^ (2 * p) * (p : ℝ) / ((N : ℝ) - 1)) ^ ((1 : ℝ) / 3)) ∧
    0 ≤ modeProductEnergyError (starGraph N) (twoLocalHamiltonian (starGraph N) h) ∧
    modeProductEnergyError (starGraph N) (twoLocalHamiltonian (starGraph N) h) ≤
      (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt ((N : ℝ) - 1)) +
        18 * ((2 : ℝ) ^ (2 * p) * (p : ℝ) / ((N : ℝ) - 1)) ^ ((1 : ℝ) / 3) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨σ, hσ, hnn, hle⟩ := fermionic_ground_state_approx_of_bounds (starGraph N) h hvalid
    zero_le_one hnorm (fun _ hρ ↦ fermionic_monogamy_star hN hρ) fun ρ hρ ↦
      let ⟨τ, hτ_sep, hτ_le⟩ := distinguishable_psa_star_eighteen hN hρ
      ⟨τ, hτ_sep, hτ_le.trans (mul_le_mul_of_nonneg_left (rpow_dist_le_of_log_two_pow p
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N)))) (by norm_num))⟩
  rw [one_mul] at hle; exact ⟨⟨σ, hσ, hnn, hle⟩, modeProductEnergyError_nonneg _ _,
    modeProductEnergyError_le_of_exists _ ⟨σ, hσ, hle⟩⟩

end StarGraphs

/-! ### Section 6: Corollary 12 (Two-Local Fermionic Systems on General Graphs) -/

section GeneralGraphs

/-- **Sharpened Corollary 12 (`cor:energy_full_edge`)**: retains the `1 / 4` vertex-cover factor
and the `1 / 4` and `1 / 2` degree-squared normalizations. -/
theorem fermionic_ground_state_general_graph_sharp {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (hvalid : IsValidTwoLocalTerms G h) (hnorm : ∀ i j, i < j → G.Adj i j → ‖h i j‖ ≤ 1)
    (V' : Finset V) (hV' : IsVertexCover G V') :
    let dSum4 := ∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2)
    let dSum2 := ∑ i : V, (G.degree i : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) ^ 2)
    let rhs :=
      (∑ i ∈ V', (2 : ℝ) ^ (4 * p) * Real.sqrt (G.degree i) / (4 * (G.edgeFinset.card : ℝ))) +
        47 * ((2 : ℝ) ^ (4 * p) * (p : ℝ) * edgeInvDegSum G * dSum4) ^ ((1 : ℝ) / 5) + dSum2
    (∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ ∧
      0 ≤ (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ∧
      (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ≤ rhs) ∧
    0 ≤ modeProductEnergyError G (twoLocalHamiltonian G h) ∧
    modeProductEnergyError G (twoLocalHamiltonian G h) ≤ rhs := by
  intro dSum4 dSum2 rhs
  have hcard : (Fintype.card (SiteConfig p) : ℝ) = (2 : ℝ) ^ p := by rw [Fintype.card_pi]; simp
  have hlog : Real.log (Fintype.card (SiteConfig p)) ≤ (p : ℝ) := by
    rw [hcard, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg p)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hlog_nn : 0 ≤ Real.log (Fintype.card (SiteConfig p)) :=
    Real.log_nonneg (by rw [hcard]; exact one_le_pow₀ (by norm_num))
  have hpow4 : (Fintype.card (SiteConfig p) : ℝ) ^ 4 = (2 : ℝ) ^ (4 * p) := by
    rw [hcard, ← pow_mul, mul_comm]
  have hdist : ∀ ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ, ρ.IsDensityMatrix →
      ∃ τ, IsSeparableState τ ∧ distinguishableEdgeAvg G ρ τ ≤
        47 * ((2 : ℝ) ^ (4 * p) * (p : ℝ) * edgeInvDegSum G * dSum4) ^ ((1 : ℝ) / 5) + dSum2 :=
    fun ρ hρ ↦ by
      obtain ⟨τ, hτ_sep, hτ_le⟩ := distinguishable_psa_general_graph G hρ
      refine ⟨τ, hτ_sep, hτ_le.trans (add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlog_nn)
          (edgeInvDegSum_nonneg G)) (Finset.sum_nonneg fun _ _ ↦ by positivity))
          ?_ (by norm_num)) (by norm_num)) le_rfl)⟩
      rw [hpow4]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by positivity)) (edgeInvDegSum_nonneg G))
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
  obtain ⟨σ, hσ, hnn, hle⟩ :=
    fermionic_ground_state_product_approx_quarter G h hvalid hnorm hdist V' hV'
  rw [← add_assoc] at hle
  exact ⟨⟨σ, hσ, hnn, hle⟩, modeProductEnergyError_nonneg G _,
    modeProductEnergyError_le_of_exists G ⟨σ, hσ, hle⟩⟩

/-- **Corollary 12 (`cor:energy_full_edge`, L712–720)**: for any two-local fermionic Hamiltonian
`H` on a general interaction graph `(V, E)` with `‖h i j‖ ≤ 1` and any vertex cover `V'`, there
exists a mode-product state `σ` with nonnegative energy-density error bounded by
`∑_{i ∈ V'} 2^{4p} √|E_i| / |E| + 47 (2^{4p} p (∑_e (|E_u||E_v|)⁻¹) (∑_i |E_i|²/|E|²))^{1/5}
+ 2 ∑_i |E_i|²/|E|²`. -/
theorem fermionic_ground_state_general_graph {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (hvalid : IsValidTwoLocalTerms G h) (hnorm : ∀ i j, i < j → G.Adj i j → ‖h i j‖ ≤ 1)
    (V' : Finset V) (hV' : IsVertexCover G V') :
    let dSum := ∑ i : V, (G.degree i : ℝ) ^ 2 / (G.edgeFinset.card : ℝ) ^ 2
    let rhs :=
      (∑ i ∈ V', (2 : ℝ) ^ (4 * p) * Real.sqrt (G.degree i) / (G.edgeFinset.card : ℝ)) +
        47 * ((2 : ℝ) ^ (4 * p) * (p : ℝ) * edgeInvDegSum G * dSum) ^ ((1 : ℝ) / 5) + 2 * dSum
    (∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ ∧
      0 ≤ (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ∧
      (energyExpectation (twoLocalHamiltonian G h) σ -
        groundStateEnergy (twoLocalHamiltonian G h)) / (G.edgeFinset.card : ℝ) ≤ rhs) ∧
    0 ≤ modeProductEnergyError G (twoLocalHamiltonian G h) ∧
    modeProductEnergyError G (twoLocalHamiltonian G h) ≤ rhs := by
  intro dSum rhs
  obtain ⟨⟨σ, hσ, hnn, hle⟩, _, _⟩ :=
    fermionic_ground_state_general_graph_sharp G h hvalid hnorm V' hV'
  have hd4 : (∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2)) ≤ dSum :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm (4 : ℝ), ← div_div]; exact div_le_self (by positivity) (by norm_num)
  have hrpow : ((2 : ℝ) ^ (4 * p) * (p : ℝ) * edgeInvDegSum G *
      ∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2)) ^ ((1 : ℝ) / 5) ≤
      ((2 : ℝ) ^ (4 * p) * (p : ℝ) * edgeInvDegSum G * dSum) ^ ((1 : ℝ) / 5) :=
    Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by positivity) (edgeInvDegSum_nonneg G))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)) (mul_le_mul_of_nonneg_left hd4
      (mul_nonneg (by positivity) (edgeInvDegSum_nonneg G))) (by norm_num)
  have hterm1 : (∑ i ∈ V', (2 : ℝ) ^ (4 * p) * Real.sqrt (G.degree i) /
      (4 * (G.edgeFinset.card : ℝ))) ≤ ∑ i ∈ V', (2 : ℝ) ^ (4 * p) *
      Real.sqrt (G.degree i) / (G.edgeFinset.card : ℝ) := Finset.sum_le_sum fun i _ ↦ by
    rw [mul_comm (4 : ℝ), ← div_div]; exact div_le_self (by positivity) (by norm_num)
  have hd2 : (∑ i : V, (G.degree i : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) ^ 2)) ≤ 2 * dSum :=
    (Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm (2 : ℝ), ← div_div]; exact div_le_self (by positivity) (by norm_num)).trans
      (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num))
  have hle' := hle.trans (add_le_add (add_le_add hterm1
    (mul_le_mul_of_nonneg_left hrpow (by norm_num))) hd2)
  exact ⟨⟨σ, hσ, hnn, hle'⟩, modeProductEnergyError_nonneg G _,
    modeProductEnergyError_le_of_exists G ⟨σ, hσ, hle'⟩⟩

private lemma twoSiteSpinlessHubbardEdge_half_zero_ne_zero :
    twoSiteSpinlessHubbardEdge (1 / 2) 0 ≠ 0 := fun h0 ↦ by
  let e := evenMajoranaIdx (p := 1) 0; let o := oddMajoranaIdx (p := 1) 0
  have h1 := congrArg (· * (majoranaOp (V := Fin 2) (p := 1) 1 o * majoranaOp 0 e))
    (congrArg (fermionicTwoSiteLift (V := Fin 2) (p := 1) 0 1 fin_two_zero_ne_one) h0)
  simp only [twoSiteSpinlessHubbardEdge, twoSiteSpinlessHopping, map_smul, map_sub, map_mul,
    fermionicTwoSiteLift_twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana1,
    show (2 * (0 : ℝ) : ℂ) = 0 by norm_num, zero_smul, map_zero, add_zero] at h1
  have hanti {j γ : Fin 2} (hne : (j, γ) ≠ (0, e)) :
      majoranaOp (V := Fin 2) (p := 1) 0 e * majoranaOp j γ =
        -(majoranaOp j γ * majoranaOp 0 e) :=
    eq_neg_of_add_eq_zero_left (majoranaOp_anticommute hne.symm)
  have hB : (majoranaOp (V := Fin 2) (p := 1) 0 o * majoranaOp 1 e *
      (majoranaOp 1 o * majoranaOp 0 e)).trace = 0 := (mul_eq_zero.mp (by
    rw [two_mul, add_eq_zero_iff_eq_neg]; conv_lhs =>
      rw [show majoranaOp (V := Fin 2) (p := 1) 0 o * majoranaOp 1 e * (majoranaOp 1 o *
          majoranaOp 0 e) = (majoranaOp 0 o * majoranaOp 1 e * majoranaOp 1 o) * majoranaOp 0 e by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hanti (by simp [e, o, evenMajoranaIdx_zero_ne_odd.symm]),
        Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc (majoranaOp 0 o),
        hanti (by simp), Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_neg,
        ← Matrix.mul_assoc (majoranaOp 0 o), Matrix.mul_assoc (majoranaOp 0 o * majoranaOp 1 e),
        hanti (by simp), Matrix.mul_neg, Matrix.trace_neg])).resolve_left two_ne_zero
  dsimp only [e, o] at h1 hB
  have htr := congrArg Matrix.trace h1
  simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul,
    Matrix.trace_sub, hB, sub_zero, show (majoranaOp (V := Fin 2) (p := 1) 0
      (evenMajoranaIdx 0) * majoranaOp 1 (oddMajoranaIdx 0)) * (majoranaOp 1 (oddMajoranaIdx 0) *
      majoranaOp 0 (evenMajoranaIdx 0)) = 1 by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc
        (majoranaOp 1 (oddMajoranaIdx 0)), majoranaOp_mul_self, Matrix.one_mul,
        majoranaOp_mul_self], Matrix.trace_one, card_fockConfig, Fintype.card_fin] at htr
  ring_nf at htr; simp at htr

/-- Unconditional non-degenerate joint-hypothesis witness for `fermionic_ground_state_regular`. -/
theorem exists_fermionic_ground_state_regular_witness :
    ∃ h : Lex (Fin 1 → Fin 3) → Lex (Fin 1 → Fin 3) →
        Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ,
      (periodicGridGraph 1 3).IsRegularOfDegree 2 ∧ 0 < 2 ∧
        IsValidTwoLocalTerms (periodicGridGraph 1 3) h ∧
        (∀ i j, i < j → (periodicGridGraph 1 3).Adj i j → ‖h i j‖ ≤ 1) ∧ h ≠ 0 :=
  let ⟨hvalid, _, _, hbd⟩ := twoSiteSpinlessHubbard_props (periodicGridGraph 1 3) (1 / 2) 0
  ⟨fun _ _ ↦ twoSiteSpinlessHubbardEdge (1 / 2) 0,
    periodicGridGraph_isRegularOfDegree 1 3 (by decide), by decide, hvalid,
    fun _ _ _ _ ↦ by simpa using hbd.trans (by norm_num),
    fun h0 ↦ twoSiteSpinlessHubbardEdge_half_zero_ne_zero
      (congrFun (congrFun h0 (toLex fun _ ↦ 0)) (toLex fun _ ↦ 0))⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`fermionic_ground_state_product_approx` and `fermionic_ground_state_general_graph`. -/
theorem exists_fermionic_ground_state_product_approx_witness :
    ∃ h : Fin 3 → Fin 3 → Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ,
      IsVertexCover (starGraph 3) {0} ∧ 0 < (starGraph 3).edgeFinset.card ∧
        IsValidTwoLocalTerms (starGraph 3) h ∧
        (∀ i j, i < j → (starGraph 3).Adj i j → ‖h i j‖ ≤ 1) ∧ h ≠ 0 ∧
        (∀ ρ : Matrix (FockConfig (Fin 3) 1) (FockConfig (Fin 3) 1) ℂ,
          ρ.IsDensityMatrix → ∃ τ, IsSeparableState τ ∧
            distinguishableEdgeAvg (starGraph 3) ρ τ ≤ 18 * (2 * Real.log 2) ^ ((1 : ℝ) / 3)) :=
  let ⟨hvalid, _, _, hbd⟩ := twoSiteSpinlessHubbard_props (starGraph 3) (1 / 2) 0
  ⟨fun _ _ ↦ twoSiteSpinlessHubbardEdge (1 / 2) 0, starGraph_isVertexCover_singleton_zero,
    by rw [starGraph_edgeFinset_card]; decide, hvalid,
    fun _ _ _ _ ↦ by simpa using hbd.trans (by norm_num),
    fun h0 ↦ twoSiteSpinlessHubbardEdge_half_zero_ne_zero (congrFun (congrFun h0 0) 0),
    fun ρ hρ ↦ by
      obtain ⟨τ, hτ_sep, hτ_le⟩ := distinguishable_psa_star_eighteen (by omega : 2 ≤ 3) hρ
      exact ⟨τ, hτ_sep, hτ_le.trans_eq (by
        rw [show (Fintype.card (SiteConfig 1) : ℝ) = 2 by simp [Fintype.card_pi],
          show (2 : ℝ) ^ 2 * Real.log 2 / ((3 : ℕ) - 1) = 2 * Real.log 2 by norm_num; ring])⟩⟩

end GeneralGraphs

end Papers.arxiv_2410_08322
