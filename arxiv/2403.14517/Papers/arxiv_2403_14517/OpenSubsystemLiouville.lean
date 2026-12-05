module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Luigi Delle Site,
   "Dynamics of systems with varying number of particles: from Liouville equations to general
   master equations for open systems", arXiv:2403.14517 (v1), https://arxiv.org/abs/2403.14517,
   DOI: https://doi.org/10.21468/SciPostPhys.18.1.001. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2403_14517.LiouvillePhaseSpace

/-!
# Open-Subsystem Marginalization, Normalization Hierarchy, and Boundary Fluxes

This module formalizes the open-subsystem marginalization and boundary-coupling theory from
Section III.A (`\label{sec:LiouvilleEqns1}`) of del Razo and Delle Site (`arXiv:2403.14517v1`,
*SciPost Phys.* 18, 001 (2025)):

* Open-subsystem marginal densities $f_n$ (`\label{probdensom}`) obtained by integrating out
  $N - n$ reservoir degrees of freedom on $S_c^{N-n}$, and proof of the normalization hierarchy
  $\sum_{n=0}^N \int_{S^n} f_n(\mathbf{X}^n)\,d\mathbf{X}^n = 1$
  (`\label{eq:NormalizationHierarchy}`).
* Mean-field force term $\Psi_n$ (lines 273--279) and surface boundary flux $\Phi_n^{n+1}$
  (`\label{eq:BoundaryCondition}`, line 286) formulated on `MeasureTheory.GaussGreenBundle d`.
* Gauss--Green divergence-to-boundary flux identity on `IsGaussGreenBoundaryDomain` and an
  explicit $M \neq 1$ counterexample on `MeasureTheory.ballGaussGreenBundle3 0 1` showing that
  velocity flux $(\mathbf{p}_i / M) \cdot \mathbf{n}$ is required for mass conservation.

## Main declarations

* `Papers.arxiv_2403_14517.concatPhase`, `Papers.arxiv_2403_14517.openMarginal`:
  open-subsystem marginal probability densities (`\label{probdensom}`).
* `Papers.arxiv_2403_14517.normalization_hierarchy_eq_one`: proof of the open-subsystem
  normalization hierarchy `\label{eq:NormalizationHierarchy}`.
* `Papers.arxiv_2403_14517.meanFieldForce`, `Papers.arxiv_2403_14517.meanFieldTerm`:
  mean-field reservoir force and momentum-divergence operator $\Psi_n$.
* `Papers.arxiv_2403_14517.boundaryFluxTerm`,
  `Papers.arxiv_2403_14517.gaussGreen_velocity_flux_eq`,
  `Papers.arxiv_2403_14517.boundaryCondition_mass_counterexample`: surface boundary flux on
  `GaussGreenBundle` and $M \neq 1$ momentum-vs-velocity counterexample.

## Source correspondence

Corresponds to `dynamics_open_systems.tex` (`arXiv:2403.14517v1`):
* `\label{probdensu}`, `\label{eq:NormalizationUniverse}`, `\label{probdensom}`,
  `\label{eq:NormalizationHierarchy}`, `\label{eqliouvsub}`, `\label{eq:BoundaryCondition}`.

## Formalization notes

See `README.md#formalization-notes` item 2 for the missing $1/M$ mass factor in
`\label{eq:BoundaryCondition}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2403_14517

/-! ### Open-Subsystem Marginals and Normalization Hierarchy (`\label{eq:NormalizationHierarchy}`)
-/

/-- Concatenate an $n$-particle configuration $\mathbf{x}^n$ and an $(N - n)$-particle
configuration $\boldsymbol{\xi}_{n}^N$ into an $N$-particle configuration (`\label{probdensom}`). -/
def concatPhase {d N n : ℕ} (hn : n ≤ N) (x : PhaseN d n) (y : PhaseN d (N - n)) :
    PhaseN d N :=
  fun k : Fin N ↦
    if hk : k.val < n then x ⟨k.val, hk⟩
    else y ⟨k.val - n, by omega⟩

/-- Open-subsystem $n$-particle marginal probability density (`\label{probdensom}`, line 247):
$f_n(\mathbf{X}^n) = \binom{N}{n} \int_{(S_c)^{N-n}} F_N(\mathbf{X}^n, \boldsymbol{\Xi}_n^N)\,
d\boldsymbol{\Xi}_n^N$ for $n \le N$, and $0$ for $n > N$. -/
def openMarginal {d : ℕ} (μ : Measure (PhasePoint d)) (N : ℕ) (Sc : Set (PhasePoint d))
    (F : PhaseN d N → ℝ) (n : ℕ) (x : PhaseN d n) : ℝ :=
  if hn : n ≤ N then
    (Nat.choose N n : ℝ) *
      ∫ y : PhaseN d (N - n) in Set.pi Set.univ (fun _ ↦ Sc),
        F (concatPhase hn x y) ∂(Measure.pi fun _ : Fin (N - n) ↦ μ)
  else 0

/-- Open-subsystem normalization hierarchy theorem (`\label{eq:NormalizationHierarchy}`, line 258):
for any permutation-symmetric integrable $N$-particle universe density $F_N$ normalized on
$S_{\mathrm{univ}}^N = (S \sqcup S_c)^N$, the open-subsystem marginal densities satisfy
$\sum_{n=0}^N \int_{S^n} f_n(\mathbf{X}^n)\,d\mathbf{X}^n = 1$. -/
theorem normalization_hierarchy_eq_one {d N : ℕ} {μ : Measure (PhasePoint d)}
    [SigmaFinite μ] {S Sc : Set (PhasePoint d)}
    (hS_meas : MeasurableSet S) (hSc_meas : MeasurableSet Sc) (hdisj : Disjoint S Sc)
    {F : PhaseN d N → ℝ}
    (hF_int : IntegrableOn F (Set.pi Set.univ (fun _ : Fin N ↦ S ∪ Sc))
      (Measure.pi fun _ : Fin N ↦ μ))
    (hF_symm : IsPermSymmetric F)
    (hF_norm : ∫ z : PhaseN d N in Set.pi Set.univ (fun _ : Fin N ↦ S ∪ Sc), F z
      ∂(Measure.pi fun _ : Fin N ↦ μ) = 1) :
    ∑ n ∈ Finset.range (N + 1),
      ∫ x : PhaseN d n in Set.pi Set.univ (fun _ : Fin n ↦ S),
        openMarginal μ N Sc F n x ∂(Measure.pi fun _ : Fin n ↦ μ) = 1 := by
  classical
  let cyl : Finset (Fin N) → Set (PhaseN d N) := fun I ↦
    Set.pi Set.univ (fun k : Fin N ↦ if k ∈ I then S else Sc)
  have hcyl_meas : ∀ I : Finset (Fin N), MeasurableSet (cyl I) := fun I ↦
    MeasurableSet.univ_pi fun k ↦ by split_ifs <;> assumption
  have huniv_eq : Set.pi Set.univ (fun _ : Fin N ↦ S ∪ Sc) = ⋃ I : Finset (Fin N), cyl I := by
    ext z
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_union, Set.mem_iUnion, cyl]
    constructor
    · intro hz
      refine ⟨Finset.univ.filter (fun k : Fin N ↦ z k ∈ S), fun k ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact h
      · exact (hz k).resolve_left h
    · rintro ⟨I, hI⟩ k
      have hk := hI k
      split_ifs at hk with h
      · exact Or.inl hk
      · exact Or.inr hk
  have hcyl_disj :
      Set.Pairwise (Finset.univ : Finset (Finset (Fin N))) (Function.onFun Disjoint cyl) := by
    intro I _ J _ hIJ
    rw [Function.onFun, Set.disjoint_left]
    intro z hzI hzJ
    apply hIJ
    ext k
    have h1 := hzI k (Set.mem_univ k)
    have h2 := hzJ k (Set.mem_univ k)
    by_cases hkI : k ∈ I <;> by_cases hkJ : k ∈ J
    · simp [hkI, hkJ]
    · simp only [hkI, ↓reduceIte, hkJ] at h1 h2
      exact absurd h2 (Set.disjoint_left.mp hdisj h1)
    · simp only [hkI, ↓reduceIte, hkJ] at h1 h2
      exact absurd h1 (Set.disjoint_left.mp hdisj h2)
    · simp [hkI, hkJ]
  have hsum_all :
      (∑ I : Finset (Fin N),
        ∫ z in cyl I, F z ∂(Measure.pi fun _ : Fin N ↦ μ)) = 1 := by
    have huniv_bi : Set.pi Set.univ (fun _ : Fin N ↦ S ∪ Sc) =
        ⋃ I ∈ (Finset.univ : Finset (Finset (Fin N))), cyl I := by
      simpa using huniv_eq
    rw [← MeasureTheory.integral_biUnion_finset Finset.univ
      (fun I _ ↦ hcyl_meas I) hcyl_disj
      (fun I _ ↦ hF_int.mono_set (huniv_bi ▸ Set.subset_biUnion_of_mem (Finset.mem_univ I))),
      ← huniv_bi, hF_norm]
  have hfiber : ∀ I : Finset (Fin N),
      (∫ z in cyl I, F z ∂(Measure.pi fun _ : Fin N ↦ μ)) =
        ∫ x : PhaseN d I.card in Set.pi Set.univ (fun _ : Fin I.card ↦ S),
          ∫ y : PhaseN d (N - I.card) in Set.pi Set.univ (fun _ : Fin (N - I.card) ↦ Sc),
            F (concatPhase (by simpa using Finset.card_le_univ I) x y)
              ∂(Measure.pi fun _ : Fin (N - I.card) ↦ μ)
            ∂(Measure.pi fun _ : Fin I.card ↦ μ) := by
    intro I
    let n := I.card
    have hn : n ≤ N := by simpa using Finset.card_le_univ I
    have hIc : (Iᶜ : Finset (Fin N)).card = N - n := by
      rw [Finset.card_compl, Fintype.card_fin]
    let eI : Fin n ≃ I := (I.orderIsoOfFin rfl).toEquiv
    let eIc : Fin (N - n) ≃ {x : Fin N // x ∉ I} :=
      (((Iᶜ : Finset (Fin N)).orderIsoOfFin hIc).toEquiv).trans
        (Equiv.subtypeEquivRight fun x ↦ Finset.mem_compl)
    let eSumN : Fin n ⊕ Fin (N - n) ≃ Fin N :=
      { toFun := Sum.elim (fun a ↦ ⟨a.1, by omega⟩) (fun b ↦ ⟨n + b.1, by omega⟩)
        invFun := fun k ↦
          if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - n, by omega⟩
        left_inv := fun x ↦ by
          rcases x with a | b
          · simp
          · have hnot : ¬(n + b.1 < n) := by omega
            simp [hnot]
        right_inv := fun k ↦ by
          by_cases hk : k.1 < n
          · simp [hk]
          · simp only [hk, ↓reduceDIte, Sum.elim_inr, Fin.ext_iff]
            omega }
    let σ : Equiv.Perm (Fin N) :=
      ((Equiv.sumCongr eI eIc).trans (Equiv.sumCompl (· ∈ I))).symm.trans eSumN
    let ePerm : PhaseN d N ≃ᵐ PhaseN d N :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ PhasePoint d) σ.symm
    have hmp_perm : MeasurePreserving ePerm
        (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin N ↦ μ) :=
      measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) σ.symm
    have hePerm_apply : ∀ z : PhaseN d N, ePerm z = z ∘ σ := by
      intro z; funext k; simp [ePerm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    let eSplit : PhaseN d N ≃ᵐ PhaseN d n × PhaseN d (N - n) :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ PhasePoint d) eSumN).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (N - n) ↦ PhasePoint d))
    have hmp_split : MeasurePreserving eSplit
        (Measure.pi fun _ : Fin N ↦ μ)
        ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin (N - n) ↦ μ)) :=
      (measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) eSumN).symm.trans
        (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (N - n) ↦ μ))
    have hconcat_eq : ∀ p : PhaseN d n × PhaseN d (N - n),
        concatPhase hn p.1 p.2 = eSplit.symm p := by
      intro p
      funext k
      have heSplit_symm : ∀ j : Fin N, eSplit.symm p j =
          Sum.elim p.1 p.2 (eSumN.symm j) := by
        intro j
        simp [eSplit, MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
          Equiv.piCongrLeft_apply]
        rfl
      rw [heSplit_symm]
      dsimp [concatPhase, eSumN]
      by_cases hlt : k.val < n <;> simp [hlt]
    have hmem_symm : ∀ j : Fin N, σ.symm j ∈ I ↔ j.val < n := by
      intro j
      simp only [σ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply]
      dsimp [eSumN]
      by_cases hlt : j.val < n
      · simp [hlt]
      · have hnot : (eIc ⟨j.val - n, by omega⟩).1 ∉ I :=
          (eIc ⟨j.val - n, by omega⟩).2
        simp [hlt, hnot]
    have hpre_perm : ePerm ⁻¹' cyl I =
        Set.pi Set.univ (fun k : Fin N ↦ if k.val < n then S else Sc) := by
      ext z
      simp only [Set.mem_preimage, hePerm_apply, cyl, Set.mem_pi, Set.mem_univ, forall_true_left,
        Function.comp_apply]
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · have hk := h (σ.symm k)
        simp only [Equiv.apply_symm_apply] at hk
        by_cases hlt : k.val < n
        · have hmem' : σ.symm k ∈ I := (hmem_symm k).mpr hlt
          simpa [hlt, hmem'] using hk
        · have hmem' : σ.symm k ∉ I := fun hm ↦ hlt ((hmem_symm k).mp hm)
          simpa [hlt, hmem'] using hk
      · have hk := h (σ k)
        have hmem : k ∈ I ↔ (σ k).val < n := by
          simpa using hmem_symm (σ k)
        by_cases hkI : k ∈ I
        · have hlt : (σ k).val < n := hmem.mp hkI
          simpa [hkI, hlt] using hk
        · have hlt : ¬((σ k).val < n) := fun hl ↦ hkI (hmem.mpr hl)
          simpa [hkI, hlt] using hk
    have heSplit1 : ∀ (z : PhaseN d N) (a : Fin n),
        (eSplit z).1 a = z (eSumN (Sum.inl a)) := fun _ _ ↦ rfl
    have heSplit2 : ∀ (z : PhaseN d N) (b : Fin (N - n)),
        (eSplit z).2 b = z (eSumN (Sum.inr b)) := fun _ _ ↦ rfl
    have hpre_split : eSplit ⁻¹'
        (Set.pi Set.univ (fun _ : Fin n ↦ S) ×ˢ Set.pi Set.univ (fun _ : Fin (N - n) ↦ Sc)) =
        Set.pi Set.univ (fun k : Fin N ↦ if k.val < n then S else Sc) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · rintro ⟨h1, h2⟩ k
        split_ifs with hlt
        · have h1a := h1 ⟨k.val, hlt⟩
          rwa [heSplit1] at h1a
        · have hge : n ≤ k.val := Nat.not_lt.mp hlt
          have hk_lt : k.val < N := k.2
          have h2b := h2 ⟨k.val - n, by omega⟩
          rw [heSplit2] at h2b
          have hk : eSumN (Sum.inr ⟨k.val - n, by omega⟩) = k := by
            ext; dsimp [eSumN]; omega
          rwa [hk] at h2b
      · intro hz
        refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
        · have hk := hz (eSumN (Sum.inl a))
          have hlt : (eSumN (Sum.inl a)).val < n := a.2
          rw [heSplit1]
          simpa [hlt] using hk
        · have hk := hz (eSumN (Sum.inr b))
          have hb_lt : b.val < N - n := b.2
          have hlt : ¬((eSumN (Sum.inr b)).val < n) := by dsimp [eSumN]; omega
          rw [heSplit2]
          simpa [hlt] using hk
    have h_int_eq1 :
        (∫ z in cyl I, F z ∂(Measure.pi fun _ : Fin N ↦ μ)) =
        ∫ z in Set.pi Set.univ (fun k : Fin N ↦ if k.val < n then S else Sc), F z
          ∂(Measure.pi fun _ : Fin N ↦ μ) := by
      rw [← hpre_perm, ← hmp_perm.setIntegral_preimage_emb ePerm.measurableEmbedding F (cyl I)]
      refine setIntegral_congr_fun (ePerm.measurable (hcyl_meas I)) fun z _ ↦ ?_
      rw [hePerm_apply, hF_symm σ z]
    have h_int_eq2 :
        (∫ z in Set.pi Set.univ (fun k : Fin N ↦ if k.val < n then S else Sc), F z
          ∂(Measure.pi fun _ : Fin N ↦ μ)) =
        ∫ p in Set.pi Set.univ (fun _ : Fin n ↦ S) ×ˢ Set.pi Set.univ (fun _ : Fin (N - n) ↦ Sc),
          (F ∘ eSplit.symm) p
          ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin (N - n) ↦ μ)) := by
      have hprod_meas : MeasurableSet
          (Set.pi Set.univ (fun _ : Fin n ↦ S) ×ˢ Set.pi Set.univ (fun _ : Fin (N - n) ↦ Sc)) :=
        (MeasurableSet.univ_pi fun _ ↦ hS_meas).prod (MeasurableSet.univ_pi fun _ ↦ hSc_meas)
      rw [← hpre_split, ← hmp_split.setIntegral_preimage_emb eSplit.measurableEmbedding
        (F ∘ eSplit.symm)]
      refine setIntegral_congr_fun (eSplit.measurable hprod_meas) fun z _ ↦ ?_
      simp
    rw [h_int_eq1, h_int_eq2]
    have hF_split_int : IntegrableOn (F ∘ eSplit.symm)
        (Set.pi Set.univ (fun _ : Fin n ↦ S) ×ˢ Set.pi Set.univ (fun _ : Fin (N - n) ↦ Sc))
        ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin (N - n) ↦ μ)) := by
      rw [IntegrableOn,
        ← (hmp_split.restrict_preimage_emb eSplit.measurableEmbedding _).integrable_comp_emb
          eSplit.measurableEmbedding]
      have hcomp_id : (F ∘ eSplit.symm) ∘ eSplit = F := by funext z; simp
      rw [hcomp_id, hpre_split]
      refine hF_int.mono_set ?_
      rw [huniv_eq, ← hpre_perm]
      intro z hz
      refine Set.mem_iUnion.mpr ⟨Finset.univ.filter (fun j : Fin N ↦ σ.symm j ∈ I), fun j _ ↦ ?_⟩
      have hj := hz (σ.symm j) (Set.mem_univ _)
      simp only [hePerm_apply, Function.comp_apply, Equiv.apply_symm_apply,
        Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    rw [setIntegral_prod (F ∘ eSplit.symm) hF_split_int]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ hS_meas) fun x _ ↦ ?_
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ hSc_meas) fun y _ ↦ ?_
    simp [hconcat_eq (x, y)]
  rw [← hsum_all, ← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (N + 1))
    (fun I _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)))]
  refine Finset.sum_congr rfl fun n hn_mem ↦ ?_
  have hn : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn_mem)
  have hcard :
      (Finset.univ.filter (fun I : Finset (Fin N) ↦ I.card = n)).card = Nat.choose N n := by
    have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin N)) =
        Finset.univ.filter (fun I : Finset (Fin N) ↦ I.card = n) := by
      ext I
      simp [Finset.mem_powersetCard]
    rw [← hpow, Finset.card_powersetCard, Finset.card_fin]
  have hsum_n :
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦ I.card = n),
        ∫ z in cyl I, F z ∂(Measure.pi fun _ : Fin N ↦ μ)) =
      (Nat.choose N n : ℝ) *
        ∫ x : PhaseN d n in Set.pi Set.univ (fun _ : Fin n ↦ S),
          ∫ y : PhaseN d (N - n) in Set.pi Set.univ (fun _ : Fin (N - n) ↦ Sc),
            F (concatPhase hn x y) ∂(Measure.pi fun _ : Fin (N - n) ↦ μ)
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    have hconst : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦ I.card = n),
        (∫ z in cyl I, F z ∂(Measure.pi fun _ : Fin N ↦ μ)) =
        ∫ x : PhaseN d n in Set.pi Set.univ (fun _ : Fin n ↦ S),
          ∫ y : PhaseN d (N - n) in Set.pi Set.univ (fun _ : Fin (N - n) ↦ Sc),
            F (concatPhase hn x y) ∂(Measure.pi fun _ : Fin (N - n) ↦ μ)
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      intro I hI
      have hIc : I.card = n := (Finset.mem_filter.mp hI).2
      subst hIc
      exact hfiber I
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum_n]
  simp only [openMarginal, dite_eq_left_of_eq_true (eq_true hn), integral_const_mul]

/-! ### Mean-Field Force `\Psi_n` and Boundary Flux `\Phi_n^{n+1}`
(`\label{eq:BoundaryCondition}`) -/

/-- Mean-field force $\vec{F}_{\mathrm{av}}(\mathbf{q}_i) = -\int_{S_c} \nabla_{\mathbf{q}_i}
V(\mathbf{q}_i - \mathbf{q}_j) f_2^\circ(X_j \mid X_i)\,dX_j$ exerted by reservoir particles on
particle $i$ (line 279). -/
def meanFieldForce {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Sc : Set (PhasePoint d)) (f2Cond : PhasePoint d → PhasePoint d → ℝ)
    (xi : PhasePoint d) : EuclideanSpace ℝ (Fin d) :=
  -∫ xj : PhasePoint d in Sc,
    f2Cond xj xi •
      ∑ α : Fin d, fderiv ℝ V (xi.1 - xj.1) (EuclideanSpace.single α 1) •
        EuclideanSpace.single α 1

/-- Mean-field reservoir force divergence term
$\Psi_n(\mathbf{X}^n) = -\sum_{i=1}^n \nabla_{\mathbf{p}_i} \cdot
(\vec{F}_{\mathrm{av}}(\mathbf{q}_i) f_n(\mathbf{X}^n))$ from line 273. -/
def meanFieldTerm {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Sc : Set (PhasePoint d)) (f2Cond : PhasePoint d → PhasePoint d → ℝ)
    (f : GrandDensity (PhasePoint d)) (n : ℕ) (x : PhaseN d n) : ℝ :=
  -∑ i : Fin n, divP (fun y ↦ f n y • meanFieldForce V Sc f2Cond (y i)) i x

/-- Unfolding lemma for `meanFieldTerm`. -/
theorem meanFieldTerm_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Sc : Set (PhasePoint d)) (f2Cond : PhasePoint d → PhasePoint d → ℝ)
    (f : GrandDensity (PhasePoint d)) (n : ℕ) (x : PhaseN d n) :
    meanFieldTerm V Sc f2Cond f n x =
      -∑ i : Fin n, divP (fun y ↦ f n y • meanFieldForce V Sc f2Cond (y i)) i x :=
  rfl

/-- Extend an $n$-particle configuration $\mathbf{x}^n$ by one boundary particle
$(\mathbf{q}, \mathbf{p})$ at index `Fin.last n`. -/
def appendParticle {d n : ℕ} (x : PhaseN d n) (qp : PhasePoint d) : PhaseN d (n + 1) :=
  Fin.snoc x qp

/-- Boundary flux operator $\Phi_n^{n+1}$ (`\label{eq:BoundaryCondition}`, line 286) on a
canonical `MeasureTheory.GaussGreenBundle d`, parameterized by a flux speed factor `invMass`
(`invMass = 1` gives the paper's literal momentum flux $\mathbf{p}_i \cdot \mathbf{n}$;
`invMass = 1 / M` gives the physically consistent velocity flux
$(\mathbf{p}_i / M) \cdot \mathbf{n}$). -/
def boundaryFluxTerm {d : ℕ} (D : GaussGreenBundle d) (invMass : ℝ)
    (f1Reservoir : PhasePoint d → ℝ) (f : GrandDensity (PhasePoint d))
    (n : ℕ) (x : PhaseN d n) : ℝ :=
  ((n + 1 : ℝ)) *
    ∫ q in D.boundarySet,
      ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
        (invMass * ⟪p, D.outwardNormal q⟫_ℝ) *
          (f (n + 1) (appendParticle x (q, p)) - f n x * f1Reservoir (q, -p))
        ∂volume ∂D.boundaryMeasure

/-- Unfolding lemma for `boundaryFluxTerm`. -/
theorem boundaryFluxTerm_def {d : ℕ} (D : GaussGreenBundle d) (invMass : ℝ)
    (f1Reservoir : PhasePoint d → ℝ) (f : GrandDensity (PhasePoint d))
    (n : ℕ) (x : PhaseN d n) :
    boundaryFluxTerm D invMass f1Reservoir f n x =
      ((n + 1 : ℝ)) *
        ∫ q in D.boundarySet,
          ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
            (invMass * ⟪p, D.outwardNormal q⟫_ℝ) *
              (f (n + 1) (appendParticle x (q, p)) - f n x * f1Reservoir (q, -p))
            ∂volume ∂D.boundaryMeasure :=
  rfl

/-- Gauss--Green single-particle divergence-to-boundary identity on `D : GaussGreenBundle d`:
when $\Omega$ is a Gauss--Green boundary domain, the integral of the spatial divergence of
$q \mapsto (\rho(q) / M) p$ over $\Omega$ equals $\frac{1}{M} \int_{\partial\Omega}
\langle p, \mathbf{n}(q) \rangle \rho(q)\,d\sigma(q)$ for any scalar $M \in \mathbb{R}$. -/
theorem gaussGreen_velocity_flux_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {M : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (p : EuclideanSpace ℝ (Fin d)) :
    (∫ q in Ω, fderivDivergence (fun y ↦ (ρ y / M) • p) q) =
      (1 / M) * ∫ q in frontier Ω, ⟪p, D.outwardNormal q⟫_ℝ * ρ q ∂D.boundaryMeasure := by
  rw [isGaussGreenBoundaryDomain_iff] at hGG
  have hF_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ (ρ y / M) • p) :=
    ((hρ.div_const M).smul contDiff_const)
  have hdiv := (hGG.2.2.2.2.2.2.2 _ hF_cd).2.2
  rw [hdiv, ← integral_const_mul]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun q _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm]
  ring

/-- Counterexample showing that `\label{eq:BoundaryCondition}` (line 286) with momentum flux
$\mathbf{p}_i \cdot \mathbf{n}$ (`invMass = 1`) instead of velocity flux
$(\mathbf{p}_i / M) \cdot \mathbf{n}$ (`invMass = 1 / M`) fails to balance the Liouville
spatial divergence flux on the unit ball $\Omega = B(0, 1) \subset \mathbb{R}^3$
(`MeasureTheory.ballGaussGreenBundle3 0 1`) whenever $M \neq 1$ (here $M = 2$, tested on the
radial momentum field $\mathbf{p}(\mathbf{q}) = \mathbf{q}$). -/
theorem boundaryCondition_mass_counterexample :
    let D := ballGaussGreenBundle3 0 1
    let pField : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q ↦ q
    (∫ q in D.interiorSet, fderivDivergence (fun y ↦ (1 / 2 : ℝ) • pField y) q) ≠
      1 * ∫ q in D.boundarySet, ⟪pField q, D.outwardNormal q⟫_ℝ ∂D.boundaryMeasure ∧
    (∫ q in D.interiorSet, fderivDivergence (fun y ↦ (1 / 2 : ℝ) • pField y) q) =
      (1 / 2 : ℝ) * ∫ q in D.boundarySet, ⟪pField q, D.outwardNormal q⟫_ℝ ∂D.boundaryMeasure := by
  intro D pField
  have hGG := isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one
  rw [isGaussGreenBoundaryDomain_iff] at hGG
  have hF_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) • pField y) :=
    (contDiff_const (c := (1 / 2 : ℝ))).smul contDiff_id
  have hgg_eq := (hGG.2.2.2.2.2.2.2 _ hF_cd).2.2
  have h_half :
      (∫ q in D.interiorSet, fderivDivergence (fun y ↦ (1 / 2 : ℝ) • pField y) q) =
        (1 / 2 : ℝ) *
          ∫ q in D.boundarySet, ⟪pField q, D.outwardNormal q⟫_ℝ ∂D.boundaryMeasure := by
    rw [← integral_const_mul]
    rw [hGG.1, hGG.2.1, hgg_eq]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun q _ ↦ ?_
    rw [real_inner_smul_left]
  have hdiv_val :
      (∫ q in D.interiorSet, fderivDivergence (fun y ↦ (1 / 2 : ℝ) • pField y) q) =
        (3 / 2 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have hdiv_pt : ∀ y : EuclideanSpace ℝ (Fin 3),
        fderivDivergence (fun z ↦ (1 / 2 : ℝ) • pField z) y = 3 / 2 := by
      intro y
      rw [fderivDivergence_apply]
      have hterm : ∀ j : Fin 3,
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ((1 / 2 : ℝ) • pField z).ofLp j) y
            (EuclideanSpace.single j 1) = 1 / 2 := by
        intro j
        let pj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (1 / 2 : ℝ) • EuclideanSpace.proj j
        change fderiv ℝ pj y (EuclideanSpace.single j 1) = 1 / 2
        rw [pj.fderiv]
        dsimp [pj]
        rw [smul_apply, PiLp.proj_apply, smul_eq_mul]
        change (1 / 2 : ℝ) * (Pi.single (M := fun _ : Fin 3 ↦ ℝ) j (1 : ℝ) j) = 1 / 2
        rw [Pi.single_eq_same]
        norm_num
      simp_rw [hterm]
      norm_num [Fin.sum_univ_three]
    rw [hGG.1, setIntegral_congr_fun measurableSet_ball fun y _ ↦ hdiv_pt y,
      setIntegral_const, smul_eq_mul, mul_comm]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne
  refine ⟨?_, h_half⟩
  intro hbad
  rw [h_half, one_mul] at hbad
  have hb_zero :
      (∫ q in D.boundarySet, ⟪pField q, D.outwardNormal q⟫_ℝ ∂D.boundaryMeasure) = 0 := by
    linarith
  rw [hb_zero, mul_zero] at h_half
  rw [hdiv_val] at h_half
  linarith

end Papers.arxiv_2403_14517
