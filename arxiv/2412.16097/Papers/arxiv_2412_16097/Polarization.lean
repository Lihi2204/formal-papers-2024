module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx,
   "Dual-Polarized Beyond Diagonal RIS", arXiv:2412.16097 (v2),
   https://arxiv.org/abs/2412.16097. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16097.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Dual-Polarized RIS Element Partition and Channel Decompositions

Dual-polarized RIS element partitions, channel-norm and received-power decompositions under co- and
cross-polarized configurations, and phase representation for unit-modulus LoS channels from
Sections II–III of Nerini and Clerckx, *Dual-Polarized Beyond Diagonal RIS* (`arXiv:2412.16097v2`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_16097

/-! ## Section 1: Dual-Polarized RIS Element Partition and Cardinalities -/

/-- The vertical and horizontal RIS element index sets are disjoint. -/
theorem disjoint_verticalElements_horizontalElements (N : ℕ) :
    Disjoint (verticalElements N) (horizontalElements N) := by
  rw [Finset.disjoint_left]
  intro n hV hH
  rw [mem_verticalElements] at hV
  rw [mem_horizontalElements] at hH
  omega

/-- The vertical and horizontal RIS element index sets cover `Finset.univ`. -/
theorem verticalElements_union_horizontalElements (N : ℕ) :
    verticalElements N ∪ horizontalElements N = Finset.univ := by
  ext n
  simp only [Finset.mem_union, mem_verticalElements, mem_horizontalElements, Finset.mem_univ,
    iff_true]
  omega

/-- A sum over `Fin N` splits into sums over vertical and horizontal RIS elements. -/
theorem sum_univ_eq_sum_verticalElements_add_sum_horizontalElements {N : ℕ} {M : Type*}
    [AddCommMonoid M] (f : Fin N → M) :
    (∑ n : Fin N, f n) =
      (∑ n ∈ verticalElements N, f n) + ∑ n ∈ horizontalElements N, f n := by
  rw [← verticalElements_union_horizontalElements N,
    Finset.sum_union (disjoint_verticalElements_horizontalElements N)]

/-- When $N$ is even, there are $N / 2$ vertically polarized RIS elements. -/
theorem card_verticalElements (N : ℕ) (hN : Even N) :
    (verticalElements N).card = N / 2 := by
  rcases hN with ⟨k, rfl⟩
  have hk : (k + k) / 2 = k := by omega
  have heq : verticalElements (k + k) =
      Finset.univ.image (fun i : Fin k ↦ ⟨(i : ℕ), by omega⟩) := by
    ext n
    simp only [mem_verticalElements, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hn
      exact ⟨⟨(n : ℕ), by omega⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      dsimp only
      have hi := i.isLt
      omega
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
    Finset.card_fin, hk]

/-- When $N$ is even, there are $N / 2$ horizontally polarized RIS elements. -/
theorem card_horizontalElements (N : ℕ) (hN : Even N) :
    (horizontalElements N).card = N / 2 := by
  have hsum : (verticalElements N).card + (horizontalElements N).card = N := by
    rw [← Finset.card_union_of_disjoint (disjoint_verticalElements_horizontalElements N),
      verticalElements_union_horizontalElements, Finset.card_univ, Fintype.card_fin]
  have hV := card_verticalElements N hN
  rcases hN with ⟨k, rfl⟩
  omega

/-- When $N$ is even, each polarization subset has cardinality $N / 2$. -/
theorem card_elementsOfPolarization (N : ℕ) (hN : Even N) (pol : Polarization) :
    (elementsOfPolarization N pol).card = N / 2 := by
  cases pol
  · rw [elementsOfPolarization_vertical]
    exact card_verticalElements N hN
  · rw [elementsOfPolarization_horizontal]
    exact card_horizontalElements N hN

/-- Opposite polarization element subsets are disjoint. -/
theorem disjoint_elementsOfPolarization_opposite (N : ℕ) (pol : Polarization) :
    Disjoint (elementsOfPolarization N pol) (elementsOfPolarization N pol.opposite) := by
  cases pol
  · simpa using disjoint_verticalElements_horizontalElements N
  · simpa using (disjoint_verticalElements_horizontalElements N).symm

/-- The union of a polarization subset and its opposite covers `Finset.univ`. -/
theorem elementsOfPolarization_union_opposite (N : ℕ) (pol : Polarization) :
    elementsOfPolarization N pol ∪ elementsOfPolarization N pol.opposite = Finset.univ := by
  cases pol
  · simpa using verticalElements_union_horizontalElements N
  · simpa [Finset.union_comm] using verticalElements_union_horizontalElements N

/-- A sum over `Fin N` splits into sums over a polarization subset and its opposite. -/
theorem sum_univ_eq_sum_elementsOfPolarization_add_opposite {N : ℕ} {M : Type*}
    [AddCommMonoid M] (pol : Polarization) (f : Fin N → M) :
    (∑ n : Fin N, f n) =
      (∑ n ∈ elementsOfPolarization N pol, f n) +
        ∑ n ∈ elementsOfPolarization N pol.opposite, f n := by
  rw [← elementsOfPolarization_union_opposite N pol,
    Finset.sum_union (disjoint_elementsOfPolarization_opposite N pol)]

/-- Real-cast identity `((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2` for even $N$. -/
theorem cast_div_two_of_even {N : ℕ} (hN : Even N) : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
  rcases hN with ⟨k, rfl⟩
  have hk : (k + k) / 2 = k := by omega
  rw [hk]
  push_cast
  ring

/-! ## Section 2: Polarized Channel Norm and Received-Power Decompositions -/

/-- Squared entry of the polarization power-imbalance vector for $\chi \ge 0$. -/
theorem sq_polarizationVector {N : ℕ} (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ) (n : Fin N) :
    polarizationVector N pol χ n ^ 2 = if risElementPolarization N n = pol then 1 else χ := by
  rw [polarizationVector_def]
  split_ifs
  · norm_num
  · exact Real.sq_sqrt hχ

/-- Product of opposite polarization power-imbalance entries equals $\sqrt{\chi}$. -/
theorem polarizationVector_mul_opposite {N : ℕ} (pol : Polarization) (χ : ℝ) (n : Fin N) :
    polarizationVector N pol.opposite χ n * polarizationVector N pol χ n = Real.sqrt χ := by
  rw [polarizationVector_def, polarizationVector_def]
  cases risElementPolarization N n <;> cases pol <;> simp

/-- Element-wise squared modulus of a dual-polarized channel vector. -/
theorem norm_sq_polarizedChannel {N : ℕ} (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (hTilde : Fin N → ℂ) (n : Fin N) :
    ‖polarizedChannel N pol χ hTilde n‖ ^ 2 =
      (if risElementPolarization N n = pol then 1 else χ) * ‖hTilde n‖ ^ 2 := by
  rw [polarizedChannel_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (polarizationVector_nonneg N pol χ n), mul_pow,
    sq_polarizationVector pol hχ]

/-- Element-wise modulus of a dual-polarized channel vector. -/
theorem norm_polarizedChannel {N : ℕ} (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (hTilde : Fin N → ℂ) (n : Fin N) :
    ‖polarizedChannel N pol χ hTilde n‖ = polarizationVector N pol χ n * ‖hTilde n‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (polarizationVector_nonneg N pol χ n) (norm_nonneg _))).mp ?_
  rw [norm_sq_polarizedChannel pol hχ, mul_pow, sq_polarizationVector pol hχ]

/-- Squared Euclidean norm decomposition of a dual-polarized channel vector into co-polarized
and cross-polarized element subsets. -/
theorem sum_norm_sq_polarizedChannel {N : ℕ} (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (hTilde : Fin N → ℂ) :
    (∑ n : Fin N, ‖polarizedChannel N pol χ hTilde n‖ ^ 2) =
      (∑ n ∈ elementsOfPolarization N pol, ‖hTilde n‖ ^ 2) +
        χ * ∑ n ∈ elementsOfPolarization N pol.opposite, ‖hTilde n‖ ^ 2 := by
  rw [sum_univ_eq_sum_elementsOfPolarization_add_opposite pol]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mem_elementsOfPolarization] at hn
    rw [norm_sq_polarizedChannel pol hχ, ite_eq_left_iff.mpr fun h ↦ (h hn).elim, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mem_elementsOfPolarization] at hn
    have hne : risElementPolarization N n ≠ pol := by
      rw [hn]
      exact Polarization.opposite_ne_self pol
    rw [norm_sq_polarizedChannel pol hχ, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

/-- Element-wise channel product modulus under identical Tx and Rx polarizations. -/
theorem norm_polarizedChannel_mul_same {N : ℕ} (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (hR hT : Fin N → ℂ) (n : Fin N) :
    ‖polarizedChannel N pol χ hR n * polarizedChannel N pol χ hT n‖ =
      (if risElementPolarization N n = pol then 1 else χ) * ‖hR n * hT n‖ := by
  rw [norm_mul, norm_polarizedChannel pol hχ, norm_polarizedChannel pol hχ]
  calc
    polarizationVector N pol χ n * ‖hR n‖ * (polarizationVector N pol χ n * ‖hT n‖) =
        polarizationVector N pol χ n ^ 2 * (‖hR n‖ * ‖hT n‖) := by ring
    _ = (if risElementPolarization N n = pol then 1 else χ) * ‖hR n * hT n‖ := by
        rw [sq_polarizationVector pol hχ, norm_mul]

/-- Co-polarized single-connected RIS received-power decomposition:
$P_R^{\mathrm{Single}} = \left(\sum_{n \in \mathcal{E}_{\mathrm{pol}}} |[\tilde{\mathbf{h}}_R]_n
[\tilde{\mathbf{h}}_T]_n| + \chi \sum_{n \in \mathcal{E}_{\overline{\mathrm{pol}}}}
|[\tilde{\mathbf{h}}_R]_n [\tilde{\mathbf{h}}_T]_n|\right)^2$. -/
theorem singleReceivedPower_polarizedChannel_same {N : ℕ} (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (hR hT : Fin N → ℂ) :
    singleReceivedPower (polarizedChannel N pol χ hR) (polarizedChannel N pol χ hT) =
      ((∑ n ∈ elementsOfPolarization N pol, ‖hR n * hT n‖) +
        χ * ∑ n ∈ elementsOfPolarization N pol.opposite, ‖hR n * hT n‖) ^ 2 := by
  rw [singleReceivedPower_def]
  congr 1
  rw [sum_univ_eq_sum_elementsOfPolarization_add_opposite pol]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mem_elementsOfPolarization] at hn
    rw [norm_polarizedChannel_mul_same pol hχ, ite_eq_left_iff.mpr fun h ↦ (h hn).elim, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mem_elementsOfPolarization] at hn
    have hne : risElementPolarization N n ≠ pol := by
      rw [hn]
      exact Polarization.opposite_ne_self pol
    rw [norm_polarizedChannel_mul_same pol hχ, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

/-- Vertically co-polarized single-connected RIS received-power decomposition. -/
theorem singleReceivedPower_polarizedChannel_vertical {N : ℕ} {χ : ℝ} (hχ : 0 ≤ χ)
    (hR hT : Fin N → ℂ) :
    singleReceivedPower (polarizedChannel N .vertical χ hR) (polarizedChannel N .vertical χ hT) =
      ((∑ n ∈ verticalElements N, ‖hR n * hT n‖) +
        χ * ∑ n ∈ horizontalElements N, ‖hR n * hT n‖) ^ 2 := by
  rw [singleReceivedPower_polarizedChannel_same .vertical hχ,
    elementsOfPolarization_vertical, Polarization.opposite_vertical,
    elementsOfPolarization_horizontal]

/-- Co-polarized fully-connected BD-RIS received-power decomposition. -/
theorem fullyReceivedPower_polarizedChannel_same {N : ℕ} (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (hR hT : Fin N → ℂ) :
    fullyReceivedPower (polarizedChannel N pol χ hR) (polarizedChannel N pol χ hT) =
      ((∑ n ∈ elementsOfPolarization N pol, ‖hR n‖ ^ 2) +
        χ * ∑ n ∈ elementsOfPolarization N pol.opposite, ‖hR n‖ ^ 2) *
      ((∑ n ∈ elementsOfPolarization N pol, ‖hT n‖ ^ 2) +
        χ * ∑ n ∈ elementsOfPolarization N pol.opposite, ‖hT n‖ ^ 2) := by
  rw [fullyReceivedPower_def, sum_norm_sq_polarizedChannel pol hχ,
    sum_norm_sq_polarizedChannel pol hχ]

/-- Vertically co-polarized fully-connected BD-RIS received-power decomposition. -/
theorem fullyReceivedPower_polarizedChannel_vertical {N : ℕ} {χ : ℝ} (hχ : 0 ≤ χ)
    (hR hT : Fin N → ℂ) :
    fullyReceivedPower (polarizedChannel N .vertical χ hR) (polarizedChannel N .vertical χ hT) =
      ((∑ n ∈ verticalElements N, ‖hR n‖ ^ 2) +
        χ * ∑ n ∈ horizontalElements N, ‖hR n‖ ^ 2) *
      ((∑ n ∈ verticalElements N, ‖hT n‖ ^ 2) +
        χ * ∑ n ∈ horizontalElements N, ‖hT n‖ ^ 2) := by
  rw [fullyReceivedPower_polarizedChannel_same .vertical hχ,
    elementsOfPolarization_vertical, Polarization.opposite_vertical,
    elementsOfPolarization_horizontal]

/-- Under opposite Tx and Rx polarizations, each element-wise channel product satisfies
$|[\mathbf{h}_R]_n [\mathbf{h}_T]_n| = \sqrt{\chi}\, |[\tilde{\mathbf{h}}_R]_n
[\tilde{\mathbf{h}}_T]_n|$. -/
theorem norm_polarizedChannel_mul_opposite {N : ℕ} {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hR hT : Fin N → ℂ) (n : Fin N) :
    ‖polarizedChannel N polR χ hR n * polarizedChannel N polT χ hT n‖ =
      Real.sqrt χ * ‖hR n * hT n‖ := by
  subst hpol
  rw [polarizedChannel_apply, polarizedChannel_apply, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (polarizationVector_nonneg N polT.opposite χ n),
    Real.norm_of_nonneg (polarizationVector_nonneg N polT χ n)]
  calc
    polarizationVector N polT.opposite χ n * ‖hR n‖ *
        (polarizationVector N polT χ n * ‖hT n‖) =
        (polarizationVector N polT.opposite χ n * polarizationVector N polT χ n) *
          (‖hR n‖ * ‖hT n‖) := by ring
    _ = Real.sqrt χ * ‖hR n * hT n‖ := by
        rw [polarizationVector_mul_opposite, norm_mul]

/-- Under opposite Tx and Rx polarizations, the single-connected RIS received power scales by
$\chi$: $P_R^{\mathrm{Single}}(\mathbf{h}_R, \mathbf{h}_T) =
\chi P_R^{\mathrm{Single}}(\tilde{\mathbf{h}}_R, \tilde{\mathbf{h}}_T)$. -/
theorem singleReceivedPower_polarizedChannel_opposite {N : ℕ} {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ) (hR hT : Fin N → ℂ) :
    singleReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      χ * singleReceivedPower hR hT := by
  rw [singleReceivedPower_def, singleReceivedPower_def]
  simp_rw [norm_polarizedChannel_mul_opposite hpol]
  rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt hχ]

/-! ## Section 3: Phase Representation of Line-of-Sight Channels -/

/-- Every unit-modulus LoS channel vector $\tilde{\mathbf{h}} \in \mathbb{C}^N$ admits phases
$\varphi_n \in [0, 2\pi)$ such that $\tilde{h}_n = e^{j \varphi_n}$. -/
theorem exists_phases_losChannel_eq {N : ℕ} {hTilde : Fin N → ℂ} (hh : IsLoSChannel hTilde) :
    ∃ φ : Fin N → ℝ, (∀ n, 0 ≤ φ n ∧ φ n < 2 * Real.pi) ∧ losChannel φ = hTilde := by
  let φ : Fin N → ℝ := fun n ↦
    if 0 ≤ Complex.arg (hTilde n) then Complex.arg (hTilde n)
    else Complex.arg (hTilde n) + 2 * Real.pi
  refine ⟨φ, fun n ↦ ?_, funext fun n ↦ ?_⟩
  · dsimp [φ]
    have hgt := Complex.neg_pi_lt_arg (hTilde n)
    have hle := Complex.arg_le_pi (hTilde n)
    have hpi := Real.pi_pos
    split_ifs with hnonneg
    · exact ⟨hnonneg, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rw [losChannel_apply]
    have hexp_arg : Complex.exp (Complex.I * (Complex.arg (hTilde n) : ℂ)) = hTilde n := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (hTilde n)
      rw [hh.norm_eq_one n, Complex.ofReal_one, one_mul, mul_comm] at h1
      exact h1
    dsimp [φ]
    split_ifs with hnonneg
    · exact hexp_arg
    · push_cast
      rw [mul_add, Complex.exp_add, hexp_arg, mul_comm Complex.I, Complex.exp_two_pi_mul_I,
        mul_one]

end Papers.arxiv_2412_16097
