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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2403_14517.GeneralMasterEquation

/-!
# Chemical Diffusion Master Equation (CDME) for Reaction-Diffusion Processes

This module formalizes Section IV.A (`\label{sec:mastereqRD}`, `\label{sec:mastereqRD1}`,
`\label{sec:ABC}`) of del Razo and Delle Site (`arXiv:2403.14517v1`,
*SciPost Phys.* 18, 001 (2025)):

* Multi-particle Fokker--Planck diffusion generator `\label{eq:diffope}`, potential-derived drift
  (line 389), and isotropic zero-drift Laplacian reduction (line 391).
* General $M$-reaction chemical diffusion master equation `\label{eq:CDMEgeneral}` with
  reaction operators decomposed into gain and loss $\mathcal{R}_n^{(r)} = \mathcal{G}_n^{(r)} -
  \mathcal{L}_n^{(r)}$.
* Single-species bimolecular coagulation $A + A \to A$ (`\label{CDME_n}`): per-reaction loss
  `L_{i,j}` (`\label{eq:lossperreaction}`), total loss `\label{eq:loss2A-1A}`, per-reaction gain
  `G_k` (`\label{eq:gainperreaction}`), total gain `\label{eq:gainkA-lA}` with combinatorial
  prefactor $\frac{n(n+1)}{2}\frac{1}{n} = \frac{n+1}{2}$, preservation of permutation symmetry,
  sectorwise gain--loss integral balance, and column-wise probability conservation
  `\label{eq:probConservQnm}`.
* Multi-species bimolecular reaction $A + B \to C$ (`\label{sec:ABC}`, `\label{CDME:ABC}`):
  gain and loss operators and exact sectorwise particle-count conservation.

## Main declarations

* `Papers.arxiv_2403_14517.fpDiffusionOp`, `Papers.arxiv_2403_14517.potentialDrift`,
  `Papers.arxiv_2403_14517.fpLaplacianOp`: multi-particle Fokker--Planck diffusion operators.
* `Papers.arxiv_2403_14517.cdmeGeneralRHS`: general $M$-reaction CDME right-hand side.
* `Papers.arxiv_2403_14517.lossPerReaction`, `Papers.arxiv_2403_14517.totalLossAA`,
  `Papers.arxiv_2403_14517.gainPerReaction`, `Papers.arxiv_2403_14517.totalGainAA`:
  single-species $A + A \to A$ operators.
* `Papers.arxiv_2403_14517.totalLossAA_permSymmetric`: permutation-symmetry preservation for
  total $A + A \to A$ loss.
* `Papers.arxiv_2403_14517.gainAA_integral_eq_lossAA_integral`,
  `Papers.arxiv_2403_14517.cdmeCouplingAA`: gain--loss integral identity and coupling operator.
* `Papers.arxiv_2403_14517.Species3Density`, `Papers.arxiv_2403_14517.gainABC`,
  `Papers.arxiv_2403_14517.lossABC`,
  `Papers.arxiv_2403_14517.gainABC_integral_eq_lossABC_integral`:
  multi-species $A + B \to C$ CDME and gain--loss balance.

## Source correspondence

Corresponds to `dynamics_open_systems.tex` (`arXiv:2403.14517v1`):
* `\label{sec:mastereqRD1}`, `\label{eq:CDMEnormalization}`, `\label{eq:CDMEgeneral}`,
  `\label{CDME_n}`, `\label{eq:diffope}`, `\label{eq:lossperreaction}`, `\label{eq:loss2A-1A}`,
  `\label{eq:gainperreaction}`, `\label{eq:gainkA-lA}`, `\label{sec:ABC}`, `\label{CDME:ABC}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2403_14517

/-! ### Multi-Particle Fokker--Planck Diffusion Operator (`\label{eq:diffope}`) -/

/-- Coordinate partial derivative $\partial_{q_{i,\alpha}} \varphi(\mathbf{q})$ on configuration
space $(\mathbb{R}^d)^n$. -/
def configPartial {d n : ℕ} (φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin n) (α : Fin d) (q : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun qi : EuclideanSpace ℝ (Fin d) ↦ φ (Function.update q i qi))
    (q i) (EuclideanSpace.single α 1)

/-- Unfolding lemma for `configPartial`. -/
theorem configPartial_def {d n : ℕ} (φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin n) (α : Fin d) (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    configPartial φ i α q =
      fderiv ℝ (fun qi : EuclideanSpace ℝ (Fin d) ↦ φ (Function.update q i qi))
        (q i) (EuclideanSpace.single α 1) :=
  rfl

/-- Multi-particle Fokker--Planck diffusion generator `\label{eq:diffope}` (line 384):
$\mathcal{D}_n f_n = \sum_{i=1}^n \nabla_i \cdot (A_i f_n) +
\sum_{i,j=1}^n \nabla_i \cdot (D_{ij} \nabla_j f_n)$. -/
def fpDiffusionOp {d n : ℕ}
    (A : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → EuclideanSpace ℝ (Fin d))
    (D : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin n, ∑ α : Fin d,
    configPartial (fun y ↦ A y i α * f y) i α q) +
  (∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin d,
    configPartial (fun y ↦ ∑ β : Fin d, D y i j α β * configPartial f j β y) i α q)

/-- Potential-derived drift $A_i(\mathbf{q}) = -\sum_{j=1}^n D_{ij}(\mathbf{q}) \nabla_j
U(\mathbf{q})$ from line 389. -/
def potentialDrift {d n : ℕ}
    (D : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (U : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ α : Fin d,
    (-∑ j : Fin n, ∑ β : Fin d, D q i j α β * configPartial U j β q) •
      EuclideanSpace.single α 1

/-- Isotropic scalar Laplacian operator $\sum_{i=1}^n D \Delta_i f_n(\mathbf{q})$ from line 391. -/
def fpLaplacianOp {d n : ℕ} (Dconst : ℝ)
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ∑ α : Fin d, configPartial (fun y ↦ Dconst * configPartial f i α y) i α q

/-- Reduction of `fpDiffusionOp` to `fpLaplacianOp Dconst` in the absence of drift ($A = 0$) and
under constant isotropic diffusion $D_{ij} = \delta_{ij} D I_d$ (line 391). -/
theorem fpDiffusionOp_zeroDrift_isotropic {d n : ℕ} (Dconst : ℝ)
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    fpDiffusionOp (fun _ _ ↦ 0)
      (fun _ i j ↦ if i = j then Dconst • (1 : Matrix (Fin d) (Fin d) ℝ) else 0) f q =
      fpLaplacianOp Dconst f q := by
  rw [fpDiffusionOp, fpLaplacianOp]
  have hzero : (∑ i : Fin n, ∑ α : Fin d,
      configPartial (fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (0 : EuclideanSpace ℝ (Fin d)) α * f y) i α q) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    simp [configPartial]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    ext y
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [Ne.symm hβα]
    · intro hα
      exact absurd (Finset.mem_univ α) hα
  · intro j _ hji
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hij : i ≠ j := Ne.symm hji
    simp [configPartial, hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### General $M$-Reaction CDME (`\label{eq:CDMEgeneral}`) and $A + A \to A$ Coagulation -/

/-- General $M$-reaction chemical diffusion master equation right-hand side `\label{eq:CDMEgeneral}`
(lines 356--362): $\mathcal{D}_n f_n + \sum_{r=1}^M (\mathcal{G}_n^{(r)} f -
\mathcal{L}_n^{(r)} f)$. -/
def cdmeGeneralRHS {X : Type*} {M : ℕ}
    (D_op : (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ)
    (G L : Fin M → GrandDensity X → GrandDensity X)
    (f : GrandDensity X) (n : ℕ) (q : Fin n → X) : ℝ :=
  D_op n (f n) q + ∑ r : Fin M, (G r f n q - L r f n q)

/-- Pairwise loss operator $(L_{i,j} f_n)(\mathbf{q}) = f_n(\mathbf{q}) \int_{\mathbb{X}}
\lambda(y; q_i, q_j)\,dy$ for the $A + A \to A$ reaction (`\label{eq:lossperreaction}`,
line 395). -/
def lossPerReaction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) {n : ℕ} (i j : Fin n)
    (f : (Fin n → X) → ℝ) (q : Fin n → X) : ℝ :=
  f q * ∫ y : X, rate y (q i, q j) ∂μ

/-- Total $n$-particle loss operator $\mathcal{L}_n f_n = \sum_{1 \le i < j \le n} L_{i,j} f_n$
for $A + A \to A$ (`\label{eq:loss2A-1A}`, line 400). -/
def totalLossAA {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) (n : ℕ)
    (f : (Fin n → X) → ℝ) (q : Fin n → X) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    lossPerReaction μ rate p.1 p.2 f q

/-- Single-product gain operator $(G_k \rho_{n+1})(\mathbf{q}) = \int_{\mathbb{X}^2}
\lambda(q_k; z_1, z_2) \rho_{n+1}(\mathbf{q}_{\setminus \{k\}}, z_1, z_2)\,dz_1\,dz_2$ for
$A + A \to A$ (`\label{eq:gainperreaction}`, line 406). -/
def gainPerReaction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) {n : ℕ} (k : Fin n)
    (ρ : (Fin (n + 1) → X) → ℝ) (q : Fin n → X) : ℝ :=
  if hn : 1 ≤ n then
    let k' : Fin ((n - 1) + 1) := Fin.cast (by omega) k
    let q_rem : Fin (n - 1) → X := fun j ↦ q (Fin.cast (by omega) (k'.succAbove j))
    ∫ z : X × X,
      rate (q k) z *
        ρ (fun idx : Fin (n + 1) ↦
          Fin.snoc (α := fun _ ↦ X) (Fin.snoc (α := fun _ ↦ X) q_rem z.1) z.2
            (Fin.cast (by omega : n + 1 = (n - 1) + 1 + 1) idx))
      ∂(μ.prod μ)
  else 0

/-- Combinatorial identity $\frac{n(n+1)}{2} \cdot \frac{1}{n} = \frac{n+1}{2}$ from
`\label{eq:gain2A-1A1}` (line 416) for $n \ge 1$. -/
theorem gain_prefactor_eq {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * ((n + 1 : ℝ)) / 2) * (1 / (n : ℝ)) = ((n + 1 : ℝ)) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Total $n$-particle gain operator $\mathcal{G}_n \rho_{n+1} = \frac{n+1}{2} \sum_{k=1}^n
G_k \rho_{n+1}$ for $A + A \to A$ (`\label{eq:gainkA-lA}`, line 418). -/
def totalGainAA {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) (n : ℕ)
    (ρ : (Fin (n + 1) → X) → ℝ) (q : Fin n → X) : ℝ :=
  (((n + 1 : ℝ)) / 2) * ∑ k : Fin n, gainPerReaction μ rate k ρ q

/-- Coupling matrix $\mathcal{Q}_{nm}^{A+A\to A}$ representing the $A + A \to A$ reaction
inside the general master equation framework (`\label{CDME_n}`):
$\mathcal{Q}_{n, n+1} \eta_{n+1} = \mathcal{G}_n \eta_{n+1}$,
$\mathcal{Q}_{n, n} \eta_n = -\mathcal{L}_n \eta_n$, and $0$ otherwise. -/
def cdmeCouplingAA {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) : CouplingMatrix X :=
  fun n m η q ↦
    (if h : m = n + 1 then totalGainAA μ rate n (h ▸ η) q else 0) -
      (if h : m = n then totalLossAA μ rate n (h ▸ η) q else 0)

/-- Summing `cdmeCouplingAA μ rate` over $m \in \mathbb{N}$ yields $\mathcal{G}_n f_{n+1} -
\mathcal{L}_n f_n$ from `\label{CDME_n}` (line 378). -/
theorem couplingAction_cdmeCouplingAA_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) (f : GrandDensity X) (n : ℕ) (q : Fin n → X) :
    couplingAction (cdmeCouplingAA μ rate) f n q =
      totalGainAA μ rate n (f (n + 1)) q - totalLossAA μ rate n (f n) q := by
  rw [couplingAction_def]
  unfold cdmeCouplingAA
  have hgain_sum : Summable fun m : ℕ ↦
      (if h : m = n + 1 then totalGainAA μ rate n (h ▸ f m) q else 0) := by
    refine summable_of_ne_finset_zero (s := {n + 1}) fun m hm ↦ ?_
    have hne : m ≠ n + 1 := by simpa using hm
    simp [hne]
  have hloss_sum : Summable fun m : ℕ ↦
      (if h : m = n then totalLossAA μ rate n (h ▸ f m) q else 0) := by
    refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
    have hne : m ≠ n := by simpa using hm
    simp [hne]
  rw [hgain_sum.tsum_sub hloss_sum]
  congr 1
  · rw [tsum_eq_single (n + 1)]
    · simp
    · intro m hne
      simp [hne]
  · rw [tsum_eq_single n]
    · simp
    · intro m hne
      simp [hne]

/-- Preservation of permutation symmetry under `totalLossAA` when the reaction rate is symmetric
in its reactant positions $\lambda(y; x_1, x_2) = \lambda(y; x_2, x_1)$ (line 376). -/
theorem totalLossAA_permSymmetric {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {rate : X → X × X → ℝ} (hrate : ∀ y x₁ x₂, rate y (x₁, x₂) = rate y (x₂, x₁))
    {n : ℕ} {f : (Fin n → X) → ℝ} (hf : IsPermSymmetric f) :
    IsPermSymmetric (totalLossAA μ rate n f) := by
  intro σ q
  unfold totalLossAA lossPerReaction
  simp_rw [hf σ q]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let φ : Fin n × Fin n → Fin n × Fin n := fun p ↦
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hmaps : ∀ p ∈ S, φ p ∈ S := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ p.1 ≠ σ p.2 := σ.injective.ne (ne_of_lt hlt)
    simp only [S, φ, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · exact h1
    · exact lt_of_le_of_ne (not_lt.mp h1) hne.symm
  have hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, φ p₁ = φ p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    simp only [φ] at heq
    split_ifs at heq with c1 c2 c2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
      exact Prod.ext (σ.injective ha) (σ.injective hb)
    · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
      have h_eq1 : p₁.1 = p₂.2 := σ.injective ha
      have h_eq2 : p₁.2 = p₂.1 := σ.injective hb
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
      have h_eq1 : p₁.2 = p₂.1 := σ.injective ha
      have h_eq2 : p₁.1 = p₂.2 := σ.injective hb
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
      exact Prod.ext (σ.injective hb) (σ.injective ha)
  have hsurj : ∀ r ∈ S, ∃ p, ∃ (_ : p ∈ S), φ p = r := by
    intro r hr
    have hrlt : r.1 < r.2 := (Finset.mem_filter.mp hr).2
    have hrne : σ.symm r.1 ≠ σ.symm r.2 := σ.symm.injective.ne (ne_of_lt hrlt)
    by_cases hord : σ.symm r.1 < σ.symm r.2
    · refine ⟨(σ.symm r.1, σ.symm r.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord⟩, ?_⟩
      simp [φ, hrlt]
    · refine ⟨(σ.symm r.2, σ.symm r.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hord) hrne.symm⟩, ?_⟩
      simp [φ, not_lt.mpr (le_of_lt hrlt)]
  refine Finset.sum_bij (fun p _ ↦ φ p) hmaps hinj hsurj fun p hp ↦ ?_
  simp only [φ]
  split_ifs with h1
  · rfl
  · congr 1
    ext y
    exact hrate y (q (σ p.1)) (q (σ p.2))

private lemma integrable_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    (∫ x, ∑ i ∈ s, f i x ∂ν) = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_eq s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Sectorwise gain--loss integral identity for $A + A \to A$: for any permutation-symmetric
integrable $(n + 1)$-particle density $\eta$, the integrated gain in sector $n$ equals the
integrated loss in sector $n + 1$:
$\int_{X^n} (\mathcal{G}_n \eta)(\mathbf{q})\,d\mathbf{q} =
\int_{X^{n+1}} (\mathcal{L}_{n+1} \eta)(\mathbf{x})\,d\mathbf{x}$. -/
theorem gainAA_integral_eq_lossAA_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) {n : ℕ}
    {η : (Fin (n + 1) → X) → ℝ}
    (hint_gain : ∀ k : Fin n,
      Integrable (gainPerReaction μ rate k η) (Measure.pi fun _ : Fin n ↦ μ))
    (hint_loss : ∀ (i j : Fin (n + 1)), i < j →
      Integrable (lossPerReaction μ rate i j η) (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hFubini : ∀ (k : Fin n) (i j : Fin (n + 1)), i < j →
      (∫ q : Fin n → X, gainPerReaction μ rate k η q ∂(Measure.pi fun _ : Fin n ↦ μ)) =
      ∫ x : Fin (n + 1) → X, lossPerReaction μ rate i j η x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    sectorIntegral μ n (totalGainAA μ rate n η) =
      sectorIntegral μ (n + 1) (totalLossAA μ rate (n + 1) η) := by
  rw [sectorIntegral_def, sectorIntegral_def]
  unfold totalGainAA totalLossAA
  rw [integral_const_mul, integral_finset_sum_eq Finset.univ (fun k _ ↦ hint_gain k),
    integral_finset_sum_eq _ (fun p hp ↦ hint_loss p.1 p.2 (Finset.mem_filter.mp hp).2)]
  have hpair_card :
      (Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2)).card =
        Nat.choose (n + 1) 2 := by
    have hbij :
        (Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2)).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin (n + 1)))).card := by
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hm1 := Finset.ext_iff.mp heq p₁.1
        have hm2 := Finset.ext_iff.mp heq p₁.2
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_iff] at hm1 hm2
        rcases hm1 with ha | ha <;> rcases hm2 with hb | hb
        · rw [ha, hb] at h1; exact absurd h1 (lt_irrefl _)
        · exact Prod.ext ha hb
        · rw [ha, hb] at h1; exact absurd (lt_trans h1 h2) (lt_irrefl _)
        · rw [ha, hb] at h1; exact absurd h1 (lt_irrefl _)
      · intro s hs
        rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
        rcases hs with ⟨_, a, b, hab, rfl⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact absurd rfl hab
        · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
          ext z; simp [or_comm]
    simp [hbij, Finset.card_powersetCard]
  by_cases hn0 : n = 0
  · subst hn0
    have hemp : (Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 < p.2)) = ∅ := by
      ext ⟨a, b⟩
      fin_cases a
      fin_cases b
      simp
    simp [hemp]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let k₀ : Fin n := ⟨0, hn_pos⟩
    let i₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let j₀ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn_pos⟩
    have hij₀ : i₀ < j₀ := Nat.zero_lt_one
    have hG_const : ∀ k : Fin n,
        (∫ q : Fin n → X, gainPerReaction μ rate k η q ∂(Measure.pi fun _ : Fin n ↦ μ)) =
        ∫ x : Fin (n + 1) → X, lossPerReaction μ rate i₀ j₀ η x
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
      fun k ↦ hFubini k i₀ j₀ hij₀
    have hL_const : ∀ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
        (∫ x : Fin (n + 1) → X, lossPerReaction μ rate p.1 p.2 η x
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) =
        ∫ x : Fin (n + 1) → X, lossPerReaction μ rate i₀ j₀ η x
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
      intro p hp
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [← hFubini k₀ p.1 p.2 hp_lt, hFubini k₀ i₀ j₀ hij₀]
    rw [Finset.sum_congr rfl (fun k _ ↦ hG_const k),
      Finset.sum_congr rfl hL_const,
      Finset.sum_const, Finset.sum_const, Finset.card_fin, hpair_card,
      nsmul_eq_mul, nsmul_eq_mul]
    have hchoose : ((Nat.choose (n + 1) 2 : ℕ) : ℝ) = ((n + 1 : ℝ) * (n : ℝ)) / 2 := by
      have hnat : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
        rw [Nat.choose_two_right]
        have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
        rw [hsub]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
      have hcast : (2 : ℝ) * (Nat.choose (n + 1) 2 : ℝ) = ((n + 1 : ℝ) * (n : ℝ)) := by
        exact_mod_cast hnat
      linarith
    rw [hchoose]
    ring

/-! ### Multi-Species $A + B \to C$ CDME (`\label{sec:ABC}`, `\label{CDME:ABC}`) -/

/-- Three-species probability density family $f_{a,b,c}(\mathbf{q}^a, \mathbf{q}^b, \mathbf{q}^c)$
for species $A, B, C$ (`\label{sec:ABC}`, line 436). -/
abbrev Species3Density (X : Type*) : Type _ :=
  (a b c : ℕ) → (Fin a → X) → (Fin b → X) → (Fin c → X) → ℝ

/-- Gain operator for the bimolecular reaction $A + B \to C$ (`\label{CDME:ABC}`, lines 443--445):
$\frac{(a+1)(b+1)}{c} \sum_{\xi=1}^c \int_{\mathbb{X}^2} \lambda(q_\xi^c; z, z')
f_{a+1,b+1,c-1}((\mathbf{q}^a, z), (\mathbf{q}^b, z'), \mathbf{q}^c_{\setminus\{\xi\}})\,dz\,dz'$
for $c \ge 1$, and $0$ for $c = 0$. -/
def gainABC {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) (f : Species3Density X)
    (a b c : ℕ) (qa : Fin a → X) (qb : Fin b → X) (qc : Fin c → X) : ℝ :=
  if hc : 1 ≤ c then
    (((a + 1 : ℝ)) * ((b + 1 : ℝ)) / (c : ℝ)) *
      ∑ ξ : Fin c,
        ∫ z : X × X,
          rate (qc ξ) z *
            f (a + 1) (b + 1) (c - 1)
              (Fin.snoc qa z.1) (Fin.snoc qb z.2)
              (fun j : Fin (c - 1) ↦
                qc (Fin.cast (by omega)
                  ((Fin.cast (by omega : c = (c - 1) + 1) ξ).succAbove j)))
          ∂(μ.prod μ)
  else 0

/-- Loss operator for the bimolecular reaction $A + B \to C$ (`\label{CDME:ABC}`, line 446):
$f_{a,b,c}(\mathbf{q}^a, \mathbf{q}^b, \mathbf{q}^c)
\sum_{\mu=1}^a \sum_{\nu=1}^b \int_{\mathbb{X}} \lambda(y; q_\mu^a, q_\nu^b)\,dy$. -/
def lossABC {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) (f : Species3Density X)
    (a b c : ℕ) (qa : Fin a → X) (qb : Fin b → X) (qc : Fin c → X) : ℝ :=
  f a b c qa qb qc *
    ∑ i : Fin a, ∑ j : Fin b, ∫ y : X, rate y (qa i, qb j) ∂μ

/-- Sectorwise gain--loss balance for $A + B \to C$: for every $(a, b, c) \in \mathbb{N}^3$, if the
single-event Fubini integral of $\lambda(y; z, z') \eta_{a+1,b+1,c}(\dots)$ is independent of
particle labels, then the integrated gain into sector $(a, b, c + 1)$ equals the integrated loss
out of sector $(a + 1, b + 1, c)$. -/
theorem gainABC_integral_eq_lossABC_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rate : X → X × X → ℝ) (η : Species3Density X) (a b c : ℕ)
    (hFubini : ∀ (ξ : Fin (c + 1)) (i : Fin (a + 1)) (j : Fin (b + 1)),
      (∫ qa : Fin a → X, ∫ qb : Fin b → X, ∫ qc : Fin (c + 1) → X,
        ∫ z : X × X,
          rate (qc ξ) z *
            η (a + 1) (b + 1) c
              (Fin.snoc qa z.1) (Fin.snoc qb z.2)
              (fun k : Fin c ↦ qc (ξ.succAbove k))
          ∂(μ.prod μ)
        ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ)
        ∂(Measure.pi fun _ : Fin b ↦ μ)
        ∂(Measure.pi fun _ : Fin a ↦ μ)) =
      ∫ qa' : Fin (a + 1) → X, ∫ qb' : Fin (b + 1) → X, ∫ qc' : Fin c → X,
        η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
        ∂(Measure.pi fun _ : Fin c ↦ μ)
        ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ)
        ∂(Measure.pi fun _ : Fin (a + 1) ↦ μ))
    (hint_gain : ∀ (ξ : Fin (c + 1)) (qa : Fin a → X) (qb : Fin b → X),
      Integrable (fun qc : Fin (c + 1) → X ↦
        ∫ z : X × X,
          rate (qc ξ) z *
            η (a + 1) (b + 1) c
              (Fin.snoc qa z.1) (Fin.snoc qb z.2)
              (fun k : Fin c ↦ qc (ξ.succAbove k))
          ∂(μ.prod μ))
        (Measure.pi fun _ : Fin (c + 1) ↦ μ))
    (hint_gain_b : ∀ (ξ : Fin (c + 1)) (qa : Fin a → X),
      Integrable (fun qb : Fin b → X ↦
        ∫ qc : Fin (c + 1) → X,
          ∫ z : X × X,
            rate (qc ξ) z *
              η (a + 1) (b + 1) c
                (Fin.snoc qa z.1) (Fin.snoc qb z.2)
                (fun k : Fin c ↦ qc (ξ.succAbove k))
            ∂(μ.prod μ)
          ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ))
        (Measure.pi fun _ : Fin b ↦ μ))
    (hint_gain_a : ∀ ξ : Fin (c + 1),
      Integrable (fun qa : Fin a → X ↦
        ∫ qb : Fin b → X,
          ∫ qc : Fin (c + 1) → X,
            ∫ z : X × X,
              rate (qc ξ) z *
                η (a + 1) (b + 1) c
                  (Fin.snoc qa z.1) (Fin.snoc qb z.2)
                  (fun k : Fin c ↦ qc (ξ.succAbove k))
              ∂(μ.prod μ)
            ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ)
          ∂(Measure.pi fun _ : Fin b ↦ μ))
        (Measure.pi fun _ : Fin a ↦ μ))
    (hint_loss : ∀ (i : Fin (a + 1)) (j : Fin (b + 1))
      (qa' : Fin (a + 1) → X) (qb' : Fin (b + 1) → X),
      Integrable (fun qc' : Fin c → X ↦
        η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ)
        (Measure.pi fun _ : Fin c ↦ μ))
    (hint_loss_b : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)) (qa' : Fin (a + 1) → X),
      Integrable (fun qb' : Fin (b + 1) → X ↦
        ∫ qc' : Fin c → X,
          η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
          ∂(Measure.pi fun _ : Fin c ↦ μ))
        (Measure.pi fun _ : Fin (b + 1) ↦ μ))
    (hint_loss_a : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)),
      Integrable (fun qa' : Fin (a + 1) → X ↦
        ∫ qb' : Fin (b + 1) → X,
          ∫ qc' : Fin c → X,
            η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
            ∂(Measure.pi fun _ : Fin c ↦ μ)
          ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ))
        (Measure.pi fun _ : Fin (a + 1) ↦ μ)) :
    (∫ qa : Fin a → X, ∫ qb : Fin b → X, ∫ qc : Fin (c + 1) → X,
      gainABC μ rate η a b (c + 1) qa qb qc
      ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ)
      ∂(Measure.pi fun _ : Fin b ↦ μ)
      ∂(Measure.pi fun _ : Fin a ↦ μ)) =
    ∫ qa' : Fin (a + 1) → X, ∫ qb' : Fin (b + 1) → X, ∫ qc' : Fin c → X,
      lossABC μ rate η (a + 1) (b + 1) c qa' qb' qc'
      ∂(Measure.pi fun _ : Fin c ↦ μ)
      ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ)
      ∂(Measure.pi fun _ : Fin (a + 1) ↦ μ) := by
  let I₀ :=
    ∫ qa' : Fin (a + 1) → X, ∫ qb' : Fin (b + 1) → X, ∫ qc' : Fin c → X,
      η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' 0, qb' 0) ∂μ
      ∂(Measure.pi fun _ : Fin c ↦ μ)
      ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ)
      ∂(Measure.pi fun _ : Fin (a + 1) ↦ μ)
  have hLHS :
      (∫ qa : Fin a → X, ∫ qb : Fin b → X, ∫ qc : Fin (c + 1) → X,
        gainABC μ rate η a b (c + 1) qa qb qc
        ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ)
        ∂(Measure.pi fun _ : Fin b ↦ μ)
        ∂(Measure.pi fun _ : Fin a ↦ μ)) =
      (((a + 1 : ℝ)) * ((b + 1 : ℝ))) * I₀ := by
    have hc_pos : 1 ≤ c + 1 := Nat.le_add_left 1 c
    have hc_ne : ((c + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
    have hsimp_gain : ∀ qa qb qc,
        gainABC μ rate η a b (c + 1) qa qb qc =
          (((a + 1 : ℝ)) * ((b + 1 : ℝ)) / ((c + 1 : ℕ) : ℝ)) *
            ∑ ξ : Fin (c + 1),
              ∫ z : X × X,
                rate (qc ξ) z *
                  η (a + 1) (b + 1) c
                    (Fin.snoc qa z.1) (Fin.snoc qb z.2)
                    (fun k : Fin c ↦ qc (ξ.succAbove k))
                ∂(μ.prod μ) := by
      intro qa qb qc
      simp [gainABC, hc_pos]
    simp_rw [hsimp_gain, integral_const_mul]
    have hswap_c : ∀ qa qb,
        (∫ qc : Fin (c + 1) → X,
          ∑ ξ : Fin (c + 1),
            ∫ z : X × X,
              rate (qc ξ) z *
                η (a + 1) (b + 1) c
                  (Fin.snoc qa z.1) (Fin.snoc qb z.2)
                  (fun k : Fin c ↦ qc (ξ.succAbove k))
              ∂(μ.prod μ)
          ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ)) =
        ∑ ξ : Fin (c + 1),
          ∫ qc : Fin (c + 1) → X,
            ∫ z : X × X,
              rate (qc ξ) z *
                η (a + 1) (b + 1) c
                  (Fin.snoc qa z.1) (Fin.snoc qb z.2)
                  (fun k : Fin c ↦ qc (ξ.succAbove k))
              ∂(μ.prod μ)
            ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ) :=
      fun qa qb ↦ integral_finset_sum_eq Finset.univ fun ξ _ ↦ hint_gain ξ qa qb
    simp_rw [hswap_c]
    have hswap_b : ∀ qa,
        (∫ qb : Fin b → X,
          ∑ ξ : Fin (c + 1),
            ∫ qc : Fin (c + 1) → X,
              ∫ z : X × X,
                rate (qc ξ) z *
                  η (a + 1) (b + 1) c
                    (Fin.snoc qa z.1) (Fin.snoc qb z.2)
                    (fun k : Fin c ↦ qc (ξ.succAbove k))
                ∂(μ.prod μ)
              ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ)
          ∂(Measure.pi fun _ : Fin b ↦ μ)) =
        ∑ ξ : Fin (c + 1),
          ∫ qb : Fin b → X,
            ∫ qc : Fin (c + 1) → X,
              ∫ z : X × X,
                rate (qc ξ) z *
                  η (a + 1) (b + 1) c
                    (Fin.snoc qa z.1) (Fin.snoc qb z.2)
                    (fun k : Fin c ↦ qc (ξ.succAbove k))
                ∂(μ.prod μ)
              ∂(Measure.pi fun _ : Fin (c + 1) ↦ μ)
            ∂(Measure.pi fun _ : Fin b ↦ μ) :=
      fun qa ↦ integral_finset_sum_eq Finset.univ fun ξ _ ↦ hint_gain_b ξ qa
    simp_rw [hswap_b]
    rw [integral_finset_sum_eq Finset.univ fun ξ _ ↦ hint_gain_a ξ]
    simp_rw [hFubini _ 0 0]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, I₀]
    field_simp [hc_ne]
  have hRHS :
      (∫ qa' : Fin (a + 1) → X, ∫ qb' : Fin (b + 1) → X, ∫ qc' : Fin c → X,
        lossABC μ rate η (a + 1) (b + 1) c qa' qb' qc'
        ∂(Measure.pi fun _ : Fin c ↦ μ)
        ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ)
        ∂(Measure.pi fun _ : Fin (a + 1) ↦ μ)) =
      (((a + 1 : ℝ)) * ((b + 1 : ℝ))) * I₀ := by
    have hloss_expand : ∀ qa' qb' qc',
        lossABC μ rate η (a + 1) (b + 1) c qa' qb' qc' =
          ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
            η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ := by
      intro qa' qb' qc'
      rw [lossABC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hloss_expand]
    have hswap_c : ∀ qa' qb',
        (∫ qc' : Fin c → X,
          ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
            η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
          ∂(Measure.pi fun _ : Fin c ↦ μ)) =
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
          ∫ qc' : Fin c → X,
            η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
            ∂(Measure.pi fun _ : Fin c ↦ μ) := by
      intro qa' qb'
      rw [integral_finset_sum_eq]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact integral_finset_sum_eq Finset.univ fun j _ ↦ hint_loss i j qa' qb'
      · intro i _
        exact integrable_finset_sum_eq Finset.univ fun j _ ↦ hint_loss i j qa' qb'
    simp_rw [hswap_c]
    have hswap_b : ∀ qa',
        (∫ qb' : Fin (b + 1) → X,
          ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
            ∫ qc' : Fin c → X,
              η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
              ∂(Measure.pi fun _ : Fin c ↦ μ)
          ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ)) =
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
          ∫ qb' : Fin (b + 1) → X,
            ∫ qc' : Fin c → X,
              η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
              ∂(Measure.pi fun _ : Fin c ↦ μ)
            ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ) := by
      intro qa'
      rw [integral_finset_sum_eq]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact integral_finset_sum_eq Finset.univ fun j _ ↦ hint_loss_b i j qa'
      · intro i _
        exact integrable_finset_sum_eq Finset.univ fun j _ ↦ hint_loss_b i j qa'
    simp_rw [hswap_b]
    rw [integral_finset_sum_eq]
    · have hconst_ij : ∀ i : Fin (a + 1), ∀ j : Fin (b + 1),
          (∫ qa' : Fin (a + 1) → X, ∫ qb' : Fin (b + 1) → X, ∫ qc' : Fin c → X,
            η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
            ∂(Measure.pi fun _ : Fin c ↦ μ)
            ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ)
            ∂(Measure.pi fun _ : Fin (a + 1) ↦ μ)) = I₀ := by
        intro i j
        rw [← hFubini 0 i j, hFubini 0 0 0]
      have hinner : ∀ i : Fin (a + 1),
          (∫ qa' : Fin (a + 1) → X,
            ∑ j : Fin (b + 1),
              ∫ qb' : Fin (b + 1) → X, ∫ qc' : Fin c → X,
                η (a + 1) (b + 1) c qa' qb' qc' * ∫ y : X, rate y (qa' i, qb' j) ∂μ
                ∂(Measure.pi fun _ : Fin c ↦ μ)
                ∂(Measure.pi fun _ : Fin (b + 1) ↦ μ)
            ∂(Measure.pi fun _ : Fin (a + 1) ↦ μ)) =
          ((b + 1 : ℝ)) * I₀ := by
        intro i
        rw [integral_finset_sum_eq Finset.univ fun j _ ↦ hint_loss_a i j]
        simp_rw [hconst_ij i]
        simp [nsmul_eq_mul]
      simp_rw [hinner]
      simp [nsmul_eq_mul, mul_assoc]
    · intro i _
      exact integrable_finset_sum_eq Finset.univ fun j _ ↦ hint_loss_a i j
  rw [hLHS, hRHS]

end Papers.arxiv_2403_14517
