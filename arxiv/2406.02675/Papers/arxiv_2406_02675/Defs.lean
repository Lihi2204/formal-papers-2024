module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Watanabe, "On perturbation around
   closed exclusion processes", arXiv:2406.02675 (v1), https://arxiv.org/abs/2406.02675v1, DOI:
   https://doi.org/10.21468/SciPostPhys.17.3.092. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Foundational Carriers and Generators for Perturbed Closed Exclusion Processes

Core configuration spaces, fixed-particle-number superselection sectors, inhomogeneous
adsorption/desorption perturbation generators, leading-order stationary state constructions, and
closed/open ASEP(-LK) operators for Masataka Watanabe, *On perturbation around closed exclusion
processes* (`arXiv:2406.02675v1`).

## Main declarations

- `Papers.arxiv_2406_02675.Config`, `Papers.arxiv_2406_02675.configEquivFinset`,
  `Papers.arxiv_2406_02675.StateSpace`, `Papers.arxiv_2406_02675.basisKet`,
  `Papers.arxiv_2406_02675.stateInner`, `Papers.arxiv_2406_02675.totalProb`,
  `Papers.arxiv_2406_02675.siteOccupation`: lattice particle configurations on `Fin L`,
  canonical bijection with occupied-site subsets `Finset (Fin L)`, total state space
  $V = \bigotimes_{i=1}^L V_i$, basis kets, standard dual pairing, total probability sum, and
  single-site particle number density $\langle \tau_i \rangle$.
- `Papers.arxiv_2406_02675.sectorFinset`, `Papers.arxiv_2406_02675.projSector`,
  `Papers.arxiv_2406_02675.sectorSubmodule`, `Papers.arxiv_2406_02675.leftSectorVec`,
  `Papers.arxiv_2406_02675.IsParticleConservingMarkov`,
  `Papers.arxiv_2406_02675.IsSectorStationaryFamily`: $N$-particle subspaces $W_N$, sector
  projections, left zero-eigenvectors $\lvert L_N \rangle = \sum_{(n)_N} \lvert (n)_N \rangle$,
  and $U(1)$ particle-number conserving Markov generators $M_0$.
- `Papers.arxiv_2406_02675.siteAdDesorpOp`, `Papers.arxiv_2406_02675.adDesorpGenerator`,
  `Papers.arxiv_2406_02675.perturbedMarkov`, `Papers.arxiv_2406_02675.sectorAdsorptionRate`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate`, `Papers.arxiv_2406_02675.sectorWeight`,
  `Papers.arxiv_2406_02675.leadingStationaryState`: local adsorption/desorption matrices $h_i$,
  total perturbation $H = \sum_{i=1}^L h_i$, perturbed Markov operator $M = M_0 + \epsilon H$,
  sector expectation rates $A_N$ and $B_N$, product weights
  $p_N = \prod_{i=1}^N \frac{A_L - A_{i-1}}{B_i}$, and leading-order stationary state
  $\lvert S \rangle = (\sum_{N=0}^L p_N)^{-1} \sum_{N=0}^L p_N \lvert S_N \rangle$.
- `Papers.arxiv_2406_02675.asepBondOp`, `Papers.arxiv_2406_02675.closedASEPGenerator`,
  `Papers.arxiv_2406_02675.asepExponent`, `Papers.arxiv_2406_02675.asepUnnormWeight`,
  `Papers.arxiv_2406_02675.closedASEPStationary`, `Papers.arxiv_2406_02675.openASEPLKAlpha`,
  `Papers.arxiv_2406_02675.openASEPLKBeta`: closed ASEP nearest-neighbor hopping matrices
  $M_{i,i+1}$, total closed ASEP generator $M_0 = \sum_{i=1}^{L-1} M_{i,i+1}$, Bethe-ansatz
  $N$-particle stationary states $\lvert S_N \rangle$, and open ASEP(-LK) inhomogeneous rate
  profiles.

## Source correspondence

- `scipost.tex` (`arXiv:2406.02675v1`):
  - Section 2, eq. (2.1)–(2.9).
  - Section 3, Theorem 1, eq. (3.1)–(3.12).
  - Section 4, eq. (4.1)–(4.5).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2406_02675

noncomputable section

/-! ### Lattice configurations and total Hilbert/state space -/

/-- A particle occupation configuration $(\tau_1, \dots, \tau_L) \in \{0, 1\}^L$ on $L$ lattice
sites, modeled as a Boolean valuation `Fin L → Bool` (`true` when a particle is present at site
$i$, `false` when absent). -/
abbrev Config (L : ℕ) : Type := Fin L → Bool

/-- Set of occupied sites `{i : Fin L | τ i = true}` associated to a configuration `τ : Config L`.
-/
def configToFinset {L : ℕ} (τ : Config L) : Finset (Fin L) :=
  Finset.univ.filter fun i ↦ τ i = true

/-- Boolean occupation configuration `i ↦ decide (i ∈ s)` associated to an occupied-site subset
`s : Finset (Fin L)`. -/
def finsetToConfig {L : ℕ} (s : Finset (Fin L)) : Config L :=
  fun i ↦ decide (i ∈ s)

/-- Canonical equivalence between Boolean occupation configurations `Config L` and occupied-site
subsets `Finset (Fin L)`. -/
def configEquivFinset (L : ℕ) : Config L ≃ Finset (Fin L) where
  toFun := configToFinset
  invFun := finsetToConfig
  left_inv τ := by
    ext i
    simp [configToFinset, finsetToConfig]
  right_inv s := by
    ext i
    simp [configToFinset, finsetToConfig]

@[simp, grind =]
theorem configEquivFinset_apply {L : ℕ} (τ : Config L) :
    configEquivFinset L τ = configToFinset τ := rfl

@[simp, grind =]
theorem configEquivFinset_symm_apply {L : ℕ} (s : Finset (Fin L)) :
    (configEquivFinset L).symm s = finsetToConfig s := rfl

@[simp, grind =]
theorem mem_configToFinset {L : ℕ} (τ : Config L) (i : Fin L) :
    i ∈ configToFinset τ ↔ τ i = true := by
  simp [configToFinset]

@[simp, grind =]
theorem finsetToConfig_apply {L : ℕ} (s : Finset (Fin L)) (i : Fin L) :
    finsetToConfig s i = decide (i ∈ s) := rfl

/-- The total state space $V = \bigotimes_{i=1}^L V_i$ of probability distributions and state
vectors over configurations on $L$ lattice sites. -/
abbrev StateSpace (L : ℕ) : Type := Finset (Fin L) → ℝ

/-- Basis ket $\lvert s \rangle$ corresponding to the particle configuration with occupied-site set
`s : Finset (Fin L)`. -/
def basisKet {L : ℕ} (s : Finset (Fin L)) : StateSpace L :=
  by classical exact Pi.single s 1

theorem basisKet_def {L : ℕ} (s : Finset (Fin L)) :
    basisKet s = (by classical exact Pi.single s 1) := rfl

@[simp, grind =]
theorem basisKet_self {L : ℕ} (s : Finset (Fin L)) : basisKet s s = 1 := by
  classical simp [basisKet_def]

theorem basisKet_of_ne {L : ℕ} {s t : Finset (Fin L)} (h : t ≠ s) : basisKet s t = 0 := by
  classical simp [basisKet_def, h]

/-- Standard Euclidean inner product (bra-ket pairing) $\langle \varphi \vert \psi \rangle =
\sum_{s} \varphi(s) \psi(s)$ on `StateSpace L`. -/
def stateInner {L : ℕ} (φ ψ : StateSpace L) : ℝ :=
  ∑ s : Finset (Fin L), φ s * ψ s

theorem stateInner_def {L : ℕ} (φ ψ : StateSpace L) :
    stateInner φ ψ = ∑ s : Finset (Fin L), φ s * ψ s := rfl

@[simp, grind =]
theorem stateInner_basisKet_left {L : ℕ} (s : Finset (Fin L)) (ψ : StateSpace L) :
    stateInner (basisKet s) ψ = ψ s := by
  classical
  simp [stateInner_def, basisKet_def, Pi.single_apply]

@[simp, grind =]
theorem stateInner_basisKet_right {L : ℕ} (φ : StateSpace L) (s : Finset (Fin L)) :
    stateInner φ (basisKet s) = φ s := by
  classical
  simp [stateInner_def, basisKet_def, Pi.single_apply]

/-- Total probability weight $\sum_{s} \psi(s)$ of a state vector $\lvert \psi \rangle \in V$. -/
def totalProb {L : ℕ} (ψ : StateSpace L) : ℝ :=
  ∑ s : Finset (Fin L), ψ s

theorem totalProb_def {L : ℕ} (ψ : StateSpace L) :
    totalProb ψ = ∑ s : Finset (Fin L), ψ s := rfl

/-- Single-site particle number density (one-point function)
$\langle \tau_i \rangle_\psi = \sum_{s \ni i} \psi(s)$ at site `i : Fin L` in state `ψ`. -/
def siteOccupation {L : ℕ} (i : Fin L) (ψ : StateSpace L) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s), ψ s

theorem siteOccupation_def {L : ℕ} (i : Fin L) (ψ : StateSpace L) :
    siteOccupation i ψ = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s), ψ s := rfl

/-! ### Fixed-particle-number sectors $W_N$ and left eigenvectors $\lvert L_N \rangle$ -/

/-- The finite set of all $N$-particle configurations $(n)_N$ on $L$ sites, represented as
`Finset.powersetCard N Finset.univ`. -/
def sectorFinset (L N : ℕ) : Finset (Finset (Fin L)) :=
  Finset.powersetCard N Finset.univ

theorem sectorFinset_def (L N : ℕ) :
    sectorFinset L N = Finset.powersetCard N Finset.univ := rfl

@[simp, grind =]
theorem mem_sectorFinset {L N : ℕ} {s : Finset (Fin L)} :
    s ∈ sectorFinset L N ↔ s.card = N := by
  simp [sectorFinset_def]

@[simp, grind =]
theorem card_sectorFinset (L N : ℕ) :
    (sectorFinset L N).card = L.choose N := by
  simp [sectorFinset_def]

/-- Linear projection $\psi \mapsto \psi\big|_{W_N}$ onto the $N$-particle subspace $W_N$. -/
def projSector (L N : ℕ) : StateSpace L →ₗ[ℝ] StateSpace L where
  toFun ψ s := if s.card = N then ψ s else 0
  map_add' ψ₁ ψ₂ := by
    ext s
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp, grind =]
theorem projSector_apply (L N : ℕ) (ψ : StateSpace L) (s : Finset (Fin L)) :
    projSector L N ψ s = if s.card = N then ψ s else 0 := rfl

/-- The $N$-particle superselection sector $W_N \subseteq V$ consisting of state vectors supported
on configurations with exactly $N$ particles. -/
def sectorSubmodule (L N : ℕ) : Submodule ℝ (StateSpace L) :=
  LinearMap.range (projSector L N)

theorem mem_sectorSubmodule_iff {L N : ℕ} {ψ : StateSpace L} :
    ψ ∈ sectorSubmodule L N ↔ ∀ s : Finset (Fin L), s.card ≠ N → ψ s = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ s hs
    simp [hs]
  · intro h
    refine ⟨ψ, ?_⟩
    ext s
    by_cases hs : s.card = N
    · simp [hs]
    · simp [hs, h s hs]

/-- The $N$-particle left eigenvector $\lvert L_N \rangle = \sum_{(n)_N} \lvert (n)_N \rangle$
of $M_0^T$ with vanishing eigenvalue (eq. (3.10)). -/
def leftSectorVec (L N : ℕ) : StateSpace L :=
  fun s ↦ if s.card = N then 1 else 0

@[simp, grind =]
theorem leftSectorVec_apply (L N : ℕ) (s : Finset (Fin L)) :
    leftSectorVec L N s = if s.card = N then 1 else 0 := rfl

theorem leftSectorVec_mem_sectorSubmodule (L N : ℕ) :
    leftSectorVec L N ∈ sectorSubmodule L N := by
  rw [mem_sectorSubmodule_iff]
  intro s hs
  simp [hs]

theorem stateInner_leftSectorVec (L N : ℕ) (ψ : StateSpace L) :
    stateInner (leftSectorVec L N) ψ = ∑ s ∈ sectorFinset L N, ψ s := by
  rw [stateInner_def, sectorFinset_def]
  have hrew : (∑ s : Finset (Fin L), leftSectorVec L N s * ψ s) =
      ∑ s : Finset (Fin L), if s.card = N then ψ s else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by rw [leftSectorVec_apply, ite_mul, one_mul, zero_mul]
  rw [hrew, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp

/-- A continuous-time Markov operator $M_0 : V \to V$ is particle-number conserving ($U(1)$
symmetric, eq. (2.5) and (3.8)–(3.10)) if it maps each $N$-particle subspace $W_N$ into itself
and has vanishing column sums on each sector ($M_0^T \lvert L_N \rangle = 0$, equivalently
$\langle L_N \vert M_0 \psi \rangle = 0$ for all $\psi \in V$ and $N$). -/
structure IsParticleConservingMarkov (L : ℕ) (M₀ : StateSpace L →ₗ[ℝ] StateSpace L) : Prop where
  /-- Each fixed-particle-number sector $W_N$ is invariant under $M_0$. -/
  maps_sector : ∀ N, ∀ ψ ∈ sectorSubmodule L N, M₀ ψ ∈ sectorSubmodule L N
  /-- Probability conservation in each sector: $\langle L_N \vert M_0 \psi \rangle = 0$. -/
  left_zero : ∀ N (ψ : StateSpace L), stateInner (leftSectorVec L N) (M₀ ψ) = 0

/-- A family $S : \mathbb{N} \to V$ is a normalized sector-stationary family for $M_0$ (eq. (3.4))
if for each $0 \le N \le L$, $\lvert S_N \rangle \in W_N$, $M_0 \lvert S_N \rangle = 0$, and
$\sum_{(n)_N} q[(n)_N] = \langle L_N \vert S_N \rangle = 1$. -/
structure IsSectorStationaryFamily (L : ℕ) (M₀ : StateSpace L →ₗ[ℝ] StateSpace L)
    (S : ℕ → StateSpace L) : Prop where
  /-- Each $\lvert S_N \rangle$ lies in the $N$-particle subspace $W_N$. -/
  mem_sector : ∀ N ≤ L, S N ∈ sectorSubmodule L N
  /-- Each $\lvert S_N \rangle$ is a stationary state of the unperturbed Markov operator $M_0$. -/
  stationary : ∀ N ≤ L, M₀ (S N) = 0
  /-- Each $\lvert S_N \rangle$ is normalized so that the sum of its $N$-particle coefficients is
  $1$. -/
  normalized : ∀ N ≤ L, stateInner (leftSectorVec L N) (S N) = 1

/-! ### Inhomogeneous adsorption/desorption perturbation and Theorem 1 weights -/

/-- Local adsorption/desorption operator
$h_i = \begin{pmatrix} -\alpha_i & \beta_i \\ \alpha_i & -\beta_i \end{pmatrix}_{V_i}$ acting at
site `i : Fin L` with adsorption rate parameter `α i` and desorption rate parameter `β i`
(eq. (2.5)). -/
def siteAdDesorpOp (L : ℕ) (α β : Fin L → ℝ) (i : Fin L) :
    StateSpace L →ₗ[ℝ] StateSpace L where
  toFun ψ s :=
    if i ∈ s then α i * ψ (s.erase i) - β i * ψ s
    else -α i * ψ s + β i * ψ (insert i s)
  map_add' ψ₁ ψ₂ := by
    ext s
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp, grind =]
theorem siteAdDesorpOp_apply (L : ℕ) (α β : Fin L → ℝ) (i : Fin L)
    (ψ : StateSpace L) (s : Finset (Fin L)) :
    siteAdDesorpOp L α β i ψ s =
      if i ∈ s then α i * ψ (s.erase i) - β i * ψ s
      else -α i * ψ s + β i * ψ (insert i s) := rfl

/-- Total inhomogeneous adsorption/desorption perturbation operator $H = \sum_{i=1}^L h_i$
(eq. (2.5)). -/
def adDesorpGenerator (L : ℕ) (α β : Fin L → ℝ) : StateSpace L →ₗ[ℝ] StateSpace L :=
  ∑ i : Fin L, siteAdDesorpOp L α β i

theorem adDesorpGenerator_apply (L : ℕ) (α β : Fin L → ℝ)
    (ψ : StateSpace L) (s : Finset (Fin L)) :
    adDesorpGenerator L α β ψ s = ∑ i : Fin L, siteAdDesorpOp L α β i ψ s := by
  simp [adDesorpGenerator, LinearMap.sum_apply]

/-- Perturbed continuous-time Markov operator $M = M_0 + \epsilon H$ (eq. (2.5)). -/
def perturbedMarkov (L : ℕ) (M₀ : StateSpace L →ₗ[ℝ] StateSpace L)
    (α β : Fin L → ℝ) (ε : ℝ) : StateSpace L →ₗ[ℝ] StateSpace L :=
  M₀ + ε • adDesorpGenerator L α β

theorem perturbedMarkov_def (L : ℕ) (M₀ : StateSpace L →ₗ[ℝ] StateSpace L)
    (α β : Fin L → ℝ) (ε : ℝ) :
    perturbedMarkov L M₀ α β ε = M₀ + ε • adDesorpGenerator L α β := rfl

/-- Sector-averaged adsorption rate
$A_N \equiv \sum_{(n)_N} q[(n)_N] \sum_{n \in (n)_N} \alpha_n$ in the $N$-particle state
$\lvert S_N \rangle$ (eq. (3.2)). -/
def sectorAdsorptionRate (L : ℕ) (S : ℕ → StateSpace L) (α : Fin L → ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ sectorFinset L N, S N s * ∑ i ∈ s, α i

theorem sectorAdsorptionRate_def (L : ℕ) (S : ℕ → StateSpace L) (α : Fin L → ℝ) (N : ℕ) :
    sectorAdsorptionRate L S α N = ∑ s ∈ sectorFinset L N, S N s * ∑ i ∈ s, α i := rfl

/-- Sector-averaged desorption rate
$B_N \equiv \sum_{(n)_N} q[(n)_N] \sum_{n \in (n)_N} \beta_n$ in the $N$-particle state
$\lvert S_N \rangle$ (eq. (3.3)). -/
def sectorDesorptionRate (L : ℕ) (S : ℕ → StateSpace L) (β : Fin L → ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ sectorFinset L N, S N s * ∑ i ∈ s, β i

theorem sectorDesorptionRate_def (L : ℕ) (S : ℕ → StateSpace L) (β : Fin L → ℝ) (N : ℕ) :
    sectorDesorptionRate L S β N = ∑ s ∈ sectorFinset L N, S N s * ∑ i ∈ s, β i := rfl

/-- Unnormalized $N$-particle sector weight
$p_N = \prod_{i=1}^N \frac{A_L - A_{i-1}}{B_i}$ (with $p_0 = 1$, eq. (3.1) and (3.24)). -/
def sectorWeight (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ) (N : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 N,
    ((sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (i - 1)) /
      sectorDesorptionRate L S β i)

theorem sectorWeight_def (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ) (N : ℕ) :
    sectorWeight L S α β N =
      ∏ i ∈ Finset.Icc 1 N,
        ((sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (i - 1)) /
          sectorDesorptionRate L S β i) := rfl

@[simp, grind =]
theorem sectorWeight_zero (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ) :
    sectorWeight L S α β 0 = 1 := by
  simp [sectorWeight_def]

/-- Leading-order stationary state
$\lvert S \rangle = \frac{1}{\sum_{N=0}^L p_N} \sum_{N=0}^L p_N \lvert S_N \rangle$ of the
perturbed Markov operator $M = M_0 + \epsilon H$ (Theorem 1, eq. (3.1), (3.12), and (3.24)). -/
def leadingStationaryState (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ) : StateSpace L :=
  (∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N)⁻¹ •
    ∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N • S N

theorem leadingStationaryState_def (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ) :
    leadingStationaryState L S α β =
      (∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N)⁻¹ •
        ∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N • S N := rfl

/-! ### Closed ASEP generator, Bethe-ansatz stationary states, and open ASEP(-LK) rate profiles -/

/-- Left site $i \in \mathrm{Fin}\,L$ of the nearest-neighbor bond `i : Fin (L - 1)`. -/
def bondLeftSite (L : ℕ) (i : Fin (L - 1)) : Fin L :=
  ⟨i.1, by omega⟩

/-- Right site $i + 1 \in \mathrm{Fin}\,L$ of the nearest-neighbor bond `i : Fin (L - 1)`. -/
def bondRightSite (L : ℕ) (i : Fin (L - 1)) : Fin L :=
  ⟨i.1 + 1, by omega⟩

theorem bondLeftSite_ne_bondRightSite (L : ℕ) (i : Fin (L - 1)) :
    bondLeftSite L i ≠ bondRightSite L i := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [bondLeftSite, bondRightSite] at hval
  omega

/-- Local two-site closed ASEP Markov hopping operator
$M_{i,i+1} = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & -q & 1 & 0 \\ 0 & q & -1 & 0 \\ 0 & 0 & 0 & 0
\end{pmatrix}_{V_i \otimes V_{i+1}}$ on bond `i : Fin (L - 1)` (eq. (2.6)), where a particle hops
right ($i \to i+1$) at rate $1$ and left ($i+1 \to i$) at rate $q$. -/
def asepBondOp (L : ℕ) (q : ℝ) (i : Fin (L - 1)) : StateSpace L →ₗ[ℝ] StateSpace L where
  toFun ψ s :=
    let u := bondLeftSite L i
    let v := bondRightSite L i
    if u ∉ s ∧ v ∈ s then -q * ψ s + ψ (insert u (s.erase v))
    else if u ∈ s ∧ v ∉ s then q * ψ (insert v (s.erase u)) - ψ s
    else 0
  map_add' ψ₁ ψ₂ := by
    ext s
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Total closed ASEP Markov matrix $M_0 = \sum_{i=1}^{L-1} M_{i,i+1}$ on $L$ sites (eq. (2.6)). -/
def closedASEPGenerator (L : ℕ) (q : ℝ) : StateSpace L →ₗ[ℝ] StateSpace L :=
  ∑ i : Fin (L - 1), asepBondOp L q i

theorem closedASEPGenerator_apply (L : ℕ) (q : ℝ) (ψ : StateSpace L) (s : Finset (Fin L)) :
    closedASEPGenerator L q ψ s = ∑ i : Fin (L - 1), asepBondOp L q i ψ s := by
  simp [closedASEPGenerator, LinearMap.sum_apply]

/-- The Bethe-ansatz exponent $\sum_{j=1}^N (L - j + 1 - n_j) =
\sum_{i \in s} (L - 1 - i) - \binom{\lvert s \rvert}{2}$ of a configuration `s : Finset (Fin L)`
(eq. (2.7)). -/
def asepExponent (L : ℕ) (s : Finset (Fin L)) : ℕ :=
  (∑ i ∈ s, (L - 1 - i.1)) - s.card.choose 2

theorem asepExponent_def (L : ℕ) (s : Finset (Fin L)) :
    asepExponent L s = (∑ i ∈ s, (L - 1 - i.1)) - s.card.choose 2 := rfl

/-- Unnormalized Bethe-ansatz weight $q^{\sum_{j=1}^N (L - j + 1 - n_j)}$ of configuration `s` in
the closed ASEP (eq. (2.7)). -/
def asepUnnormWeight (L : ℕ) (q : ℝ) (s : Finset (Fin L)) : ℝ :=
  q ^ asepExponent L s

theorem asepUnnormWeight_def (L : ℕ) (q : ℝ) (s : Finset (Fin L)) :
    asepUnnormWeight L q s = q ^ asepExponent L s := rfl

/-- Normalized $N$-particle Bethe-ansatz stationary state
$\lvert S_N \rangle = \genfrac{[}{]}{0pt}{}{L}{N}_q^{-1}
\sum_{(n)_N} q^{\sum_{j=1}^N (L - j + 1 - n_j)} \lvert (n)_N \rangle$ of the closed ASEP
(eq. (2.7) and (4.4)). -/
def closedASEPStationary (L : ℕ) (q : ℝ) (N : ℕ) : StateSpace L :=
  fun s ↦ if s.card = N then (QAnalogue.qBinom q L N)⁻¹ * asepUnnormWeight L q s else 0

@[simp, grind =]
theorem closedASEPStationary_apply (L : ℕ) (q : ℝ) (N : ℕ) (s : Finset (Fin L)) :
    closedASEPStationary L q N s =
      if s.card = N then (QAnalogue.qBinom q L N)⁻¹ * asepUnnormWeight L q s else 0 := rfl

/-- Inhomogeneous adsorption rate profile
$(\alpha_1, \dots, \alpha_L) = (\alpha, a, \dots, a, \delta)$ for the open ASEP with Langmuir
kinetics (Section 4, eq. (4.3)). -/
def openASEPLKAlpha (L : ℕ) (α a δ : ℝ) (i : Fin L) : ℝ :=
  if i.1 = 0 then α else if i.1 + 1 = L then δ else a

/-- Inhomogeneous desorption rate profile
$(\beta_1, \dots, \beta_L) = (\gamma, b, \dots, b, \beta)$ for the open ASEP with Langmuir
kinetics (Section 4, eq. (4.3)). -/
def openASEPLKBeta (L : ℕ) (γ b β : ℝ) (i : Fin L) : ℝ :=
  if i.1 = 0 then γ else if i.1 + 1 = L then β else b

end

end Papers.arxiv_2406_02675
