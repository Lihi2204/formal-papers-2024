module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Szczepanik, Emil Zak, "Utilizing
   redundancies in Qubit Hilbert Space to reduce entangling gate counts in the Unitary
   Vibrational Coupled-Cluster Method", arXiv:2412.03955, https://arxiv.org/abs/2412.03955.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03955.CostAnalysis
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 & Appendix A: TVD, Multi-Mode UVCCSDT Circuits, and Systems S-6 / S-8

This module formalizes the mathematical framework behind Section 5 and Appendix A
(`main.tex:470-568`) of Szczepanik and Zak (`arXiv:2412.03955`):

1. **Total Variation Distance (`main.tex:482`)**:
   defines `supTVD p q = sup_{S} |P(S) - Q(S)|` over all subsets `S : Finset α` and proves
   `supTVD_eq_cslib_dist : supTVD p q = dist p q` (connecting verbatim to
   `Cslib.Probability.PMF.dist` in `Cslib.Probability.StatisticalDistance`), together with
   `supTVD_circuit_measure_eq_zero` for circuits producing identical states.
2. **Multi-mode register embedding and Trotterized UVCCSDT ansätze (`main.tex:317-342, 485-505`)**:
   embeds any `m`-excitation circuit (`m ≥ 1`) acting on `m` distinct modes `(modes j)` and level
   pairs `(srcLevel j, dstLevel j)` into `Qubits (totalModeQubits d)` via `finSigmaFinEquiv`.
   Proves that the ideal `m`-excitation unitary preserves the multi-mode unary physical subspace
   `multiModePhysicalSubspace d`, that `proposedFullCircuit` agrees identically with both the
   ideal unitary and `givensFullCircuit` on `multiModePhysicalSubspace d`, and by induction that
   any Trotterized UVCC ansatz (such as UVCCSDT) achieves exact state equivalence and `supTVD = 0`.
3. **Systems S-6 (`![2, 2, 2]`, 6 qubits) and S-8 (`![2, 2, 4]`, 8 qubits) & Appendix A
   (`main.tex:485-490, 535-542`)**:
   explicitly constructs the 7-excitation S-6 and 15-excitation S-8 UVCCSDT ansätze with the
   Appendix A angles, proves their physical dimensions (`8 / 64` and `16 / 256`), exact noiseless
   state and TVD equivalence, and exact CNOT savings.
4. **Joint non-degenerate non-vacuity witness** (`nonvacuity_witness_m3`):
   simultaneously witnesses all main definitions, predicates, strict CNOT savings, subspace
   restriction, and `supTVD = 0` on concrete intended-domain objects (`m = 3`, `θ = π / 4`).
-/

public section

namespace Papers.arxiv_2412_03955

open Cslib.Quantum Matrix
open scoped Cslib.Probability.PMF

/-! ### Total Variation Distance (`main.tex:482`) and `Cslib.Probability.PMF.dist` -/

/-- Total Variation Distance (`main.tex:482`, Tsybakov 2009):
`TVD(P, Q) = sup_{S} |P(S) - Q(S)|` over all events `S : Finset α` on a finite sample space. -/
noncomputable def supTVD {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩
    fun S : Finset α ↦ |(∑ a ∈ S, (p a).toReal) - (∑ a ∈ S, (q a).toReal)|

private theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne]
  have hsum : ∑ a : α, p a = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  rw [hsum, ENNReal.toReal_one]

/-- **Equivalence with `Cslib.Probability.PMF.dist`**:
`sup_{S} |P(S) - Q(S)| = (1 / 2) ∑_a |P(a) - Q(a)| = dist p q`. -/
theorem supTVD_eq_cslib_dist {α : Type*} [Fintype α] (p q : PMF α) :
    supTVD p q = dist p q := by
  classical
  rw [Cslib.Probability.PMF.dist_eq]
  let f : α → ℝ := fun a ↦ (p a).toReal - (q a).toReal
  have hsum0 : ∑ a : α, f a = 0 := by
    simp only [f, Finset.sum_sub_distrib, pmf_sum_toReal, sub_self]
  let P : Finset α := Finset.univ.filter fun a ↦ 0 ≤ f a
  let N : Finset α := Finset.univ.filter fun a ↦ ¬ 0 ≤ f a
  have hdisj : Disjoint P N :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : P ∪ N = Finset.univ := by
    ext a
    simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, em]
  have hPN_sum : (∑ a ∈ P, f a) + (∑ a ∈ N, f a) = 0 := by
    rw [← Finset.sum_union hdisj, hunion, hsum0]
  have hP_abs : ∑ a ∈ P, |f a| = ∑ a ∈ P, f a :=
    Finset.sum_congr rfl fun a ha ↦ abs_of_nonneg (Finset.mem_filter.mp ha).2
  have hN_abs : ∑ a ∈ N, |f a| = -(∑ a ∈ N, f a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hlt : f a < 0 := lt_of_not_ge (Finset.mem_filter.mp ha).2
    exact abs_of_neg hlt
  have htot_abs : ∑ a : α, |f a| = 2 * ∑ a ∈ P, f a := by
    rw [← hunion, Finset.sum_union hdisj, hP_abs, hN_abs]
    linarith
  have hP_nonneg : 0 ≤ ∑ a ∈ P, f a :=
    Finset.sum_nonneg fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hhalf : (∑ a : α, |(p a).toReal - (q a).toReal|) / 2 = ∑ a ∈ P, f a := by
    change (∑ a : α, |f a|) / 2 = ∑ a ∈ P, f a
    rw [htot_abs]
    ring
  rw [hhalf]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun S _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    change |∑ a ∈ S, f a| ≤ ∑ a ∈ P, f a
    have hupper (T : Finset α) : ∑ a ∈ T, f a ≤ ∑ a ∈ P, f a := by
      have hsplit : ∑ a ∈ T, f a = (∑ a ∈ T \ P, f a) + ∑ a ∈ T ∩ P, f a := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T P), Finset.sdiff_union_inter]
      have hdiff_le : ∑ a ∈ T \ P, f a ≤ 0 := by
        refine Finset.sum_nonpos fun a ha ↦ ?_
        have hnotP : a ∉ P := (Finset.mem_sdiff.mp ha).2
        have hlt : ¬ 0 ≤ f a := fun h0 ↦ hnotP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        linarith
      have hinter_le : ∑ a ∈ T ∩ P, f a ≤ ∑ a ∈ P, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun a ha _ ↦ (Finset.mem_filter.mp ha).2
      linarith
    have hneg_eq : -(∑ a ∈ S, f a) = ∑ a ∈ Sᶜ, f a := by
      have hcompl := Finset.sum_add_sum_compl S f
      linarith
    rw [abs_le]
    exact ⟨by linarith [hupper Sᶜ], hupper S⟩
  · have hmem : P ∈ (Finset.univ : Finset (Finset α)) := Finset.mem_univ P
    have hle := Finset.le_sup'
      (f := fun S : Finset α ↦ |(∑ a ∈ S, (p a).toReal) - (∑ a ∈ S, (q a).toReal)|) hmem
    have hEq : |(∑ a ∈ P, (p a).toReal) - (∑ a ∈ P, (q a).toReal)| = ∑ a ∈ P, f a := by
      rw [← Finset.sum_sub_distrib]
      exact abs_of_nonneg hP_nonneg
    simpa only [supTVD, hEq] using hle

/-- Total Variation Distance is non-negative. -/
theorem supTVD_nonneg {α : Type*} [Fintype α] (p q : PMF α) :
    0 ≤ supTVD p q := by
  rw [supTVD_eq_cslib_dist]
  exact dist_nonneg

/-- Total Variation Distance between identical distributions vanishes. -/
theorem supTVD_self {α : Type*} [Fintype α] (p : PMF α) :
    supTVD p p = 0 := by
  rw [supTVD_eq_cslib_dist, dist_self]

/-- Total Variation Distance is bounded above by `1`. -/
theorem supTVD_le_one {α : Type*} [Fintype α] (p q : PMF α) :
    supTVD p q ≤ 1 := by
  rw [supTVD_eq_cslib_dist]
  exact Cslib.Probability.PMF.dist_le_one p q

/-- Identical normalized quantum states yield identical measurement distributions (`supTVD = 0`). -/
theorem supTVD_measure_eq_zero_of_eq {ι : Type*} [Fintype ι]
    {ψ₁ ψ₂ : EuclideanSpace ℂ ι} (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) (heq : ψ₁ = ψ₂) :
    supTVD (measure ψ₁ h₁) (measure ψ₂ h₂) = 0 := by
  subst heq
  exact supTVD_self _

/-- Two circuits producing the same output state on a computational basis input `x` have zero
Total Variation Distance (`supTVD = 0`) between their measurement distributions. -/
theorem supTVD_circuit_measure_eq_zero {n : ℕ} (C₁ C₂ : Circuit n) (x : Fin n → Bool)
    (heq : Circuit.eval C₁ (ket x) = Circuit.eval C₂ (ket x)) :
    supTVD (Circuit.measure C₁ x) (Circuit.measure C₂ x) = 0 := by
  have hrun : Circuit.run C₁ x = Circuit.run C₂ x := heq
  exact supTVD_measure_eq_zero_of_eq (Circuit.norm_run C₁ x) (Circuit.norm_run C₂ x) hrun

/-! ### Multi-mode register embedding and Trotterized UVCC ansätze -/

/-- The direct-mapping physical subspace on the flat `totalModeQubits d`-qubit register: states
supported exclusively on bitstrings `x` whose tagged view `x ∘ finSigmaFinEquiv` satisfies
`IsMultiModeUnary d` (`main.tex:311-313, 369`). -/
noncomputable def multiModePhysicalSubspace {M : ℕ} (d : Fin M → ℕ) :
    Submodule ℂ (Qubits (totalModeQubits d)) where
  carrier :=
    {ψ | ∀ x : Fin (totalModeQubits d) → Bool,
      ¬ IsMultiModeUnary d (x ∘ finSigmaFinEquiv) → ψ.ofLp x = 0}
  add_mem' {ψ φ} hψ hφ x hx := by simp [hψ x hx, hφ x hx]
  zero_mem' _ _ := rfl
  smul_mem' c {ψ} hψ x hx := by simp [hψ x hx]

theorem ket_mem_multiModePhysicalSubspace {M : ℕ} {d : Fin M → ℕ}
    {x : Fin (totalModeQubits d) → Bool} (hx : IsMultiModeUnary d (x ∘ finSigmaFinEquiv)) :
    ket x ∈ multiModePhysicalSubspace d := by
  intro y hy
  rw [ket_apply]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hy (h ▸ hx))

private theorem eq_sum_multiModePhysical_ket {M : ℕ} {d : Fin M → ℕ}
    {ψ : Qubits (totalModeQubits d)} (hψ : ψ ∈ multiModePhysicalSubspace d) :
    ψ = ∑ x ∈ Finset.univ.filter (fun x : Fin (totalModeQubits d) → Bool ↦
      IsMultiModeUnary d (x ∘ finSigmaFinEquiv)), ψ.ofLp x • ket x := by
  rw [← sum_smul_ket ψ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : IsMultiModeUnary d (x ∘ finSigmaFinEquiv)
  · simp [hx]
  · simp [hx, hψ x hx]

/-- The reference vibrational ground state bitstring `|0, 0, …, 0⟩` (`main.tex:486`) on the flat
`totalModeQubits d`-qubit register. -/
def refGroundBitstring {M : ℕ} (d : Fin M → ℕ) (hd : ∀ i, 0 < d i) :
    Fin (totalModeQubits d) → Bool :=
  fun q ↦ multiModeUnaryBitstring d (fun i ↦ ⟨0, hd i⟩) (finSigmaFinEquiv.symm q)

/-- Normalized reference vibrational ground state `|0, …, 0⟩` in `Qubits (totalModeQubits d)`. -/
noncomputable def refGroundKet {M : ℕ} (d : Fin M → ℕ) (hd : ∀ i, 0 < d i) :
    Qubits (totalModeQubits d) :=
  ket (refGroundBitstring d hd)

theorem refGroundKet_mem_multiModePhysicalSubspace {M : ℕ} (d : Fin M → ℕ) (hd : ∀ i, 0 < d i) :
    refGroundKet d hd ∈ multiModePhysicalSubspace d := by
  refine ket_mem_multiModePhysicalSubspace ?_
  have hcomp : refGroundBitstring d hd ∘ finSigmaFinEquiv =
      multiModeUnaryBitstring d (fun i ↦ ⟨0, hd i⟩) := by
    funext q
    change refGroundBitstring d hd (finSigmaFinEquiv q) = _
    simp only [refGroundBitstring, Equiv.symm_apply_apply]
  rw [hcomp]
  exact isMultiModeUnary_multiModeUnaryBitstring d (fun i ↦ ⟨0, hd i⟩)

private theorem sigma_snd_eq_of_eq {M : ℕ} {d : Fin M → ℕ} {ι : Type*} {f : ι → Fin M}
    {g : ∀ i, Fin (d (f i))} {i₁ i₂ : ι} (hi : i₁ = i₂) {b : Fin (d (f i₂))}
    (h : (⟨f i₁, g i₁⟩ : Σ m, Fin (d m)) = ⟨f i₂, b⟩) :
    g i₂ = b := by
  subst hi
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem place_eval_ket_eq_of_local_eq {k n : ℕ} (emb : Fin k ↪ Fin n)
    (U V : unitaryGroup (Fin k → Bool) ℂ) (x : Fin n → Bool)
    (hloc : unitaryEquiv U (ket (x ∘ emb)) = unitaryEquiv V (ket (x ∘ emb))) :
    unitaryEquiv (place emb U) (ket x) = unitaryEquiv (place emb V) (ket x) := by
  ext y
  have hmat_eq : (U : Matrix _ _ ℂ) (y ∘ emb) (x ∘ emb) =
      (V : Matrix _ _ ℂ) (y ∘ emb) (x ∘ emb) := by
    have h := congrArg (fun v : Qubits k ↦ v.ofLp (y ∘ emb)) hloc
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, place_apply, hmat_eq]

/-- Specification of a single `m`-mode vibrational excitation (`m ≥ 1`) inside an `M`-mode
direct-mapped system with mode basis sizes `d : Fin M → ℕ`: selects `m` distinct active modes
`modes`, distinct source and destination levels `srcLevel j ≠ dstLevel j` in each active mode,
and a rotation angle `angle`. -/
structure VibrationalExcitation {M : ℕ} (d : Fin M → ℕ) where
  /-- Excitation level `m` (number of active modes). -/
  level : ℕ
  /-- At least one active mode (`m ≥ 1`). -/
  hlevel : 1 ≤ level
  /-- Injection selecting the `m` distinct active modes. -/
  modes : Fin level ↪ Fin M
  /-- Source harmonic-oscillator level in each active mode (e.g. ground level `0`). -/
  srcLevel : ∀ j : Fin level, Fin (d (modes j))
  /-- Target harmonic-oscillator level in each active mode. -/
  dstLevel : ∀ j : Fin level, Fin (d (modes j))
  /-- Distinctness of source and target levels in every active mode. -/
  hdistinct : ∀ j : Fin level, srcLevel j ≠ dstLevel j
  /-- UVCC cluster rotation angle `θ`. -/
  angle : ℝ

/-- The `2 * ex.level`-qubit active-wire embedding into the flat `totalModeQubits d`-qubit register:
wire `2 * j` maps to `(ex.modes j, ex.srcLevel j)` and wire `2 * j + 1` maps to
`(ex.modes j, ex.dstLevel j)`. -/
def VibrationalExcitation.wireEmb {M : ℕ} {d : Fin M → ℕ} (ex : VibrationalExcitation d) :
    Fin (2 * ex.level) ↪ Fin (totalModeQubits d) where
  toFun k :=
    finSigmaFinEquiv
      ⟨ex.modes ⟨k.1 / 2, by omega⟩,
        if k.1 % 2 = 0 then ex.srcLevel ⟨k.1 / 2, by omega⟩
        else ex.dstLevel ⟨k.1 / 2, by omega⟩⟩
  inj' k₁ k₂ h := by
    have hsig := finSigmaFinEquiv.injective h
    have hmode : ex.modes ⟨k₁.1 / 2, by omega⟩ = ex.modes ⟨k₂.1 / 2, by omega⟩ :=
      congrArg Sigma.fst hsig
    have hj : (⟨k₁.1 / 2, by omega⟩ : Fin ex.level) = ⟨k₂.1 / 2, by omega⟩ :=
      ex.modes.injective hmode
    have hdiv : k₁.1 / 2 = k₂.1 / 2 := congrArg Fin.val hj
    have hval := sigma_snd_eq_of_eq (f := ex.modes)
      (g := fun j ↦ if k₁.1 % 2 = 0 then ex.srcLevel j else ex.dstLevel j) hj hsig
    by_cases hp1 : k₁.1 % 2 = 0 <;> by_cases hp2 : k₂.1 % 2 = 0
    · exact Fin.ext (by omega)
    · have heq : ex.srcLevel ⟨k₂.1 / 2, by omega⟩ = ex.dstLevel ⟨k₂.1 / 2, by omega⟩ := by
        simpa [hp1, hp2] using hval
      exact False.elim (ex.hdistinct ⟨k₂.1 / 2, by omega⟩ heq)
    · have heq : ex.dstLevel ⟨k₂.1 / 2, by omega⟩ = ex.srcLevel ⟨k₂.1 / 2, by omega⟩ := by
        simpa [hp1, hp2] using hval
      exact False.elim (ex.hdistinct ⟨k₂.1 / 2, by omega⟩ heq.symm)
    · exact Fin.ext (by omega)

/-- On even active wire `2 * j`, `ex.wireEmb` selects source level `ex.srcLevel j` of mode
`ex.modes j`. -/
theorem VibrationalExcitation.wireEmb_even {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) (j : Fin ex.level) :
    ex.wireEmb ⟨2 * j.1, by omega⟩ = finSigmaFinEquiv ⟨ex.modes j, ex.srcLevel j⟩ := by
  change finSigmaFinEquiv ⟨ex.modes ⟨(2 * j.1) / 2, _⟩,
    if (2 * j.1) % 2 = 0 then ex.srcLevel ⟨(2 * j.1) / 2, _⟩
    else ex.dstLevel ⟨(2 * j.1) / 2, _⟩⟩ = _
  have hdiv : (⟨(2 * j.1) / 2, by omega⟩ : Fin ex.level) = j :=
    Fin.ext (show (2 * j.1) / 2 = j.1 by omega)
  have hmod : (2 * j.1) % 2 = 0 := by omega
  congr 1
  simpa [hmod] using congrArg (fun idx : Fin ex.level ↦
    (⟨ex.modes idx, ex.srcLevel idx⟩ : Σ m, Fin (d m))) hdiv

/-- On odd active wire `2 * j + 1`, `ex.wireEmb` selects destination level `ex.dstLevel j` of mode
`ex.modes j`. -/
theorem VibrationalExcitation.wireEmb_odd {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) (j : Fin ex.level) :
    ex.wireEmb ⟨2 * j.1 + 1, by omega⟩ = finSigmaFinEquiv ⟨ex.modes j, ex.dstLevel j⟩ := by
  change finSigmaFinEquiv ⟨ex.modes ⟨(2 * j.1 + 1) / 2, _⟩,
    if (2 * j.1 + 1) % 2 = 0 then ex.srcLevel ⟨(2 * j.1 + 1) / 2, _⟩
    else ex.dstLevel ⟨(2 * j.1 + 1) / 2, _⟩⟩ = _
  have hdiv : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin ex.level) = j :=
    Fin.ext (show (2 * j.1 + 1) / 2 = j.1 by omega)
  have hne : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
  congr 1
  simpa [hne] using congrArg (fun idx : Fin ex.level ↦
    (⟨ex.modes idx, ex.dstLevel idx⟩ : Σ m, Fin (d m))) hdiv

/-- Ideal embedded `m`-excitation unitary on `Qubits (totalModeQubits d)`. -/
noncomputable def VibrationalExcitation.idealUnitary {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) : unitaryGroup (Fin (totalModeQubits d) → Bool) ℂ :=
  place ex.wireEmb (excitationUnitary ex.level ex.angle)

/-- Embedded proposed single-qubit-plus-CNOT circuit for excitation `ex`. -/
noncomputable def VibrationalExcitation.proposedCircuit {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) : Circuit (totalModeQubits d) :=
  mapCircuit ex.wireEmb (proposedFullCircuit ex.level ex.hlevel ex.angle)

/-- Embedded Givens-rotation single-qubit-plus-CNOT circuit for excitation `ex`. -/
noncomputable def VibrationalExcitation.givensCircuit {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) : Circuit (totalModeQubits d) :=
  mapCircuit ex.wireEmb (givensFullCircuit ex.level ex.hlevel ex.angle)

theorem VibrationalExcitation.givensCircuit_matrix {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) :
    Circuit.matrix ex.givensCircuit = ex.idealUnitary := by
  rw [VibrationalExcitation.givensCircuit, mapCircuit_matrix, givensFullCircuit_matrix]
  rfl

theorem VibrationalExcitation.cnotCount_proposedCircuit {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) :
    cnotCount ex.proposedCircuit = proposedExpCNOT ex.level := by
  rw [VibrationalExcitation.proposedCircuit, cnotCount_mapCircuit,
    cnotCount_proposedFullCircuit_eq]

theorem VibrationalExcitation.cnotCount_givensCircuit {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) :
    cnotCount ex.givensCircuit = givensExpCNOT ex.level := by
  rw [VibrationalExcitation.givensCircuit, cnotCount_mapCircuit,
    cnotCount_givensFullCircuit_eq]

/-- Restricting any multi-mode unary basis bitstring to `ex.wireEmb` satisfies
`IsPhysicalBitstring ex.level`. -/
theorem VibrationalExcitation.isPhysical_comp_wireEmb {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) {x : Fin (totalModeQubits d) → Bool}
    (hx : IsMultiModeUnary d (x ∘ finSigmaFinEquiv)) :
    IsPhysicalBitstring ex.level (x ∘ ex.wireEmb) := by
  have h := isPhysicalBitstring_of_multiModeUnary hx ex.modes ex.srcLevel ex.dstLevel ex.hdistinct
  refine Eq.mp (congrArg (IsPhysicalBitstring ex.level) ?_) h
  funext k
  have hk_emb : (x ∘ ex.wireEmb) k = x (finSigmaFinEquiv
      ⟨ex.modes ⟨k.1 / 2, by omega⟩,
        if k.1 % 2 = 0 then ex.srcLevel ⟨k.1 / 2, by omega⟩
        else ex.dstLevel ⟨k.1 / 2, by omega⟩⟩) := rfl
  rw [hk_emb]
  by_cases hpar : k.1 % 2 = 0
  · simp only [hpar, ↓reduceIte]
    rfl
  · simp only [hpar, ↓reduceIte]
    rfl

/-- Every ideal `m`-excitation unitary preserves the multi-mode unary physical subspace
`multiModePhysicalSubspace d`. -/
theorem VibrationalExcitation.idealUnitary_mem_multiModePhysicalSubspace {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) {ψ : Qubits (totalModeQubits d)}
    (hψ : ψ ∈ multiModePhysicalSubspace d) :
    unitaryEquiv ex.idealUnitary ψ ∈ multiModePhysicalSubspace d := by
  classical
  rw [eq_sum_multiModePhysical_ket hψ, map_sum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hx_un : IsMultiModeUnary d (x ∘ finSigmaFinEquiv) := (Finset.mem_filter.mp hx).2
  intro y hy_not
  have hval : (unitaryEquiv ex.idealUnitary (ket x)).ofLp y =
      if ∀ q, (¬ ∃ k, ex.wireEmb k = q) → y q = x q then
        (excitationUnitary ex.level ex.angle : Matrix _ _ ℂ) (y ∘ ex.wireEmb) (x ∘ ex.wireEmb)
      else 0 := by
    simp [VibrationalExcitation.idealUnitary, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
      place_apply]
  rw [hval]
  by_cases hoff : ∀ q, (¬ ∃ k, ex.wireEmb k = q) → y q = x q
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hoff hn]
    by_contra hnz
    apply hy_not
    rw [excitationUnitary_apply ex.hlevel ex.angle] at hnz
    have hcase : (y ∘ ex.wireEmb = x ∘ ex.wireEmb) ∨
        (y ∘ ex.wireEmb = excitedBitstring ex.level ∧
          x ∘ ex.wireEmb = groundBitstring ex.level) ∨
        (y ∘ ex.wireEmb = groundBitstring ex.level ∧
          x ∘ ex.wireEmb = excitedBitstring ex.level) := by
      by_cases h1 : y ∘ ex.wireEmb = groundBitstring ex.level ∧
          x ∘ ex.wireEmb = groundBitstring ex.level
      · exact Or.inl (h1.1.trans h1.2.symm)
      · by_cases h2 : y ∘ ex.wireEmb = excitedBitstring ex.level ∧
            x ∘ ex.wireEmb = excitedBitstring ex.level
        · exact Or.inl (h2.1.trans h2.2.symm)
        · by_cases h3 : y ∘ ex.wireEmb = excitedBitstring ex.level ∧
              x ∘ ex.wireEmb = groundBitstring ex.level
          · exact Or.inr (Or.inl h3)
          · by_cases h4 : y ∘ ex.wireEmb = groundBitstring ex.level ∧
                x ∘ ex.wireEmb = excitedBitstring ex.level
            · exact Or.inr (Or.inr h4)
            · by_cases h5 : y ∘ ex.wireEmb = x ∘ ex.wireEmb
              · exact Or.inl h5
              · simp [h1, h2, h3, h4, h5] at hnz
    rcases hcase with heq | ⟨hyE, hxG⟩ | ⟨hyG, hxE⟩
    · have hyx : y = x := by
        funext q
        by_cases hq : ∃ k, ex.wireEmb k = q
        · obtain ⟨k, rfl⟩ := hq
          exact congrFun heq k
        · exact hoff q hq
      exact hyx ▸ hx_un
    · intro i
      by_cases hi : ∃ j : Fin ex.level, ex.modes j = i
      · obtain ⟨j, rfl⟩ := hi
        refine ⟨ex.dstLevel j, ?_, ?_⟩
        · change y (finSigmaFinEquiv ⟨ex.modes j, ex.dstLevel j⟩) = true
          have hodd := congrFun hyE ⟨2 * j.1 + 1, by omega⟩
          have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
          simpa [Function.comp_apply, ex.wireEmb_odd j, excitedBitstring_apply, hmod] using hodd
        · intro l hl
          by_contra hne_dst
          by_cases hsrc : l = ex.srcLevel j
          · subst hsrc
            have hev := congrFun hyE ⟨2 * j.1, by omega⟩
            have hmod : (2 * j.1) % 2 = 0 := by omega
            have hfalse : y (finSigmaFinEquiv ⟨ex.modes j, ex.srcLevel j⟩) = false := by
              simpa [Function.comp_def, ex.wireEmb_even j, excitedBitstring_apply, hmod] using hev
            exact Bool.false_ne_true (hfalse.symm.trans hl)
          · have hnot_emb : ¬ ∃ k, ex.wireEmb k = finSigmaFinEquiv ⟨ex.modes j, l⟩ := by
              rintro ⟨k, hk⟩
              have hsig := finSigmaFinEquiv.injective hk
              have hjk : (⟨k.1 / 2, by omega⟩ : Fin ex.level) = j :=
                ex.modes.injective (congrArg Sigma.fst hsig)
              have hval := sigma_snd_eq_of_eq (f := ex.modes)
                (g := fun j ↦ if k.1 % 2 = 0 then ex.srcLevel j else ex.dstLevel j) hjk hsig
              by_cases hp : k.1 % 2 = 0
              · have heq : ex.srcLevel j = l := by simpa [hp] using hval
                exact hsrc heq.symm
              · have heq : ex.dstLevel j = l := by simpa [hp] using hval
                exact hne_dst heq.symm
            have hyx_l : y (finSigmaFinEquiv ⟨ex.modes j, l⟩) =
                x (finSigmaFinEquiv ⟨ex.modes j, l⟩) := hoff _ hnot_emb
            have hx_src : x (finSigmaFinEquiv ⟨ex.modes j, ex.srcLevel j⟩) = true := by
              have hev := congrFun hxG ⟨2 * j.1, by omega⟩
              have hmod : (2 * j.1) % 2 = 0 := by omega
              simpa [Function.comp_def, ex.wireEmb_even j, groundBitstring_apply, hmod] using hev
            obtain ⟨u, _, hu⟩ := hx_un (ex.modes j)
            exact hsrc ((hu l (hyx_l.symm.trans hl)).trans (hu (ex.srcLevel j) hx_src).symm)
      · have hsame : ∀ l : Fin (d i),
            y (finSigmaFinEquiv ⟨i, l⟩) = x (finSigmaFinEquiv ⟨i, l⟩) := fun l ↦
          hoff _ fun ⟨k, hk⟩ ↦
            hi ⟨⟨k.1 / 2, by omega⟩, congrArg Sigma.fst (finSigmaFinEquiv.injective hk)⟩
        obtain ⟨u, hu1, hu2⟩ := hx_un i
        refine ⟨u, ?_, fun l hl ↦ hu2 l ?_⟩
        · change y (finSigmaFinEquiv ⟨i, u⟩) = true
          rw [hsame u]
          exact hu1
        · change x (finSigmaFinEquiv ⟨i, l⟩) = true
          rw [← hsame l]
          exact hl
    · intro i
      by_cases hi : ∃ j : Fin ex.level, ex.modes j = i
      · obtain ⟨j, rfl⟩ := hi
        refine ⟨ex.srcLevel j, ?_, ?_⟩
        · change y (finSigmaFinEquiv ⟨ex.modes j, ex.srcLevel j⟩) = true
          have hev := congrFun hyG ⟨2 * j.1, by omega⟩
          have hmod : (2 * j.1) % 2 = 0 := by omega
          simpa [Function.comp_apply, ex.wireEmb_even j, groundBitstring_apply, hmod] using hev
        · intro l hl
          by_contra hne_src
          by_cases hdst : l = ex.dstLevel j
          · subst hdst
            have hodd := congrFun hyG ⟨2 * j.1 + 1, by omega⟩
            have hne0 : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
            have hfalse : y (finSigmaFinEquiv ⟨ex.modes j, ex.dstLevel j⟩) = false := by
              simpa [Function.comp_def, ex.wireEmb_odd j, groundBitstring_apply, hne0] using hodd
            exact Bool.false_ne_true (hfalse.symm.trans hl)
          · have hnot_emb : ¬ ∃ k, ex.wireEmb k = finSigmaFinEquiv ⟨ex.modes j, l⟩ := by
              rintro ⟨k, hk⟩
              have hsig := finSigmaFinEquiv.injective hk
              have hjk : (⟨k.1 / 2, by omega⟩ : Fin ex.level) = j :=
                ex.modes.injective (congrArg Sigma.fst hsig)
              have hval := sigma_snd_eq_of_eq (f := ex.modes)
                (g := fun j ↦ if k.1 % 2 = 0 then ex.srcLevel j else ex.dstLevel j) hjk hsig
              by_cases hp : k.1 % 2 = 0
              · have heq : ex.srcLevel j = l := by simpa [hp] using hval
                exact hne_src heq.symm
              · have heq : ex.dstLevel j = l := by simpa [hp] using hval
                exact hdst heq.symm
            have hyx_l : y (finSigmaFinEquiv ⟨ex.modes j, l⟩) =
                x (finSigmaFinEquiv ⟨ex.modes j, l⟩) := hoff _ hnot_emb
            have hx_dst : x (finSigmaFinEquiv ⟨ex.modes j, ex.dstLevel j⟩) = true := by
              have hodd := congrFun hxE ⟨2 * j.1 + 1, by omega⟩
              have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
              simpa [Function.comp_def, ex.wireEmb_odd j, excitedBitstring_apply, hmod] using hodd
            obtain ⟨u, _, hu⟩ := hx_un (ex.modes j)
            exact hdst ((hu l (hyx_l.symm.trans hl)).trans (hu (ex.dstLevel j) hx_dst).symm)
      · have hsame : ∀ l : Fin (d i),
            y (finSigmaFinEquiv ⟨i, l⟩) = x (finSigmaFinEquiv ⟨i, l⟩) := fun l ↦
          hoff _ fun ⟨k, hk⟩ ↦
            hi ⟨⟨k.1 / 2, by omega⟩, congrArg Sigma.fst (finSigmaFinEquiv.injective hk)⟩
        obtain ⟨u, hu1, hu2⟩ := hx_un i
        refine ⟨u, ?_, fun l hl ↦ hu2 l ?_⟩
        · change y (finSigmaFinEquiv ⟨i, u⟩) = true
          rw [hsame u]
          exact hu1
        · change x (finSigmaFinEquiv ⟨i, l⟩) = true
          rw [← hsame l]
          exact hl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hoff]

/-- **Single embedded excitation equivalence**: on `multiModePhysicalSubspace d`, the embedded
proposed circuit acts identically to both `ex.idealUnitary` and `ex.givensCircuit`. -/
theorem VibrationalExcitation.proposedCircuit_eval_eq_ideal {M : ℕ} {d : Fin M → ℕ}
    (ex : VibrationalExcitation d) {ψ : Qubits (totalModeQubits d)}
    (hψ : ψ ∈ multiModePhysicalSubspace d) :
    Circuit.eval ex.proposedCircuit ψ = unitaryEquiv ex.idealUnitary ψ := by
  rw [eq_sum_multiModePhysical_ket hψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  rw [Circuit.eval, VibrationalExcitation.proposedCircuit, mapCircuit_matrix,
    proposedFullCircuit_matrix, VibrationalExcitation.idealUnitary]
  refine place_eval_ket_eq_of_local_eq ex.wireEmb _ _ x ?_
  exact proposedUnitary_eval_eq_on_physicalSubspace ex.hlevel ex.angle
    (ket_mem_physicalSubspace (ex.isPhysical_comp_wireEmb (Finset.mem_filter.mp hx).2))

/-- Trotterized UVCC proposed circuit formed by concatenating `ex.proposedCircuit` for each
excitation in `ansatz` (`main.tex:334, 488`). -/
noncomputable def uvccProposedCircuit {M : ℕ} {d : Fin M → ℕ}
    (ansatz : List (VibrationalExcitation d)) : Circuit (totalModeQubits d) :=
  ansatz.flatMap VibrationalExcitation.proposedCircuit

/-- Trotterized UVCC Givens circuit formed by concatenating `ex.givensCircuit` for each
excitation in `ansatz` (`main.tex:488, 521`). -/
noncomputable def uvccGivensCircuit {M : ℕ} {d : Fin M → ℕ}
    (ansatz : List (VibrationalExcitation d)) : Circuit (totalModeQubits d) :=
  ansatz.flatMap VibrationalExcitation.givensCircuit

/-- **Trotterized UVCCSDT Equivalence Theorem (`main.tex:334, 488`)**:
for any multi-mode vibrational system `d`, any sequence `ansatz` of `m`-excitations (`m ≥ 1`), and
any physical input state `ψ ∈ multiModePhysicalSubspace d`, the full proposed UVCC circuit produces
the exact same state as the Givens UVCC circuit (and stays inside `multiModePhysicalSubspace d`). -/
theorem uvccProposedCircuit_eval_eq_givens {M : ℕ} {d : Fin M → ℕ}
    (ansatz : List (VibrationalExcitation d)) {ψ : Qubits (totalModeQubits d)}
    (hψ : ψ ∈ multiModePhysicalSubspace d) :
    Circuit.eval (uvccProposedCircuit ansatz) ψ = Circuit.eval (uvccGivensCircuit ansatz) ψ ∧
      Circuit.eval (uvccGivensCircuit ansatz) ψ ∈ multiModePhysicalSubspace d := by
  induction ansatz generalizing ψ with
  | nil => exact ⟨rfl, by simpa [uvccGivensCircuit] using hψ⟩
  | cons ex rest ih =>
      simp only [uvccProposedCircuit, uvccGivensCircuit, List.flatMap_cons, Circuit.eval_append]
      have h1 : Circuit.eval ex.proposedCircuit ψ = Circuit.eval ex.givensCircuit ψ := by
        rw [ex.proposedCircuit_eval_eq_ideal hψ, Circuit.eval, ex.givensCircuit_matrix]
      have hmem : Circuit.eval ex.givensCircuit ψ ∈ multiModePhysicalSubspace d := by
        rw [Circuit.eval, ex.givensCircuit_matrix]
        exact ex.idealUnitary_mem_multiModePhysicalSubspace hψ
      rw [h1]
      exact ih hmem

/-- **Exact noiseless `supTVD = 0` for any Trotterized UVCC ansatz starting from `|0, …, 0⟩`**:
the proposed UVCC circuit and the Givens UVCC circuit induce identical measurement probability
distributions (`supTVD = 0`). -/
theorem uvccProposedCircuit_supTVD_eq_zero {M : ℕ} {d : Fin M → ℕ} (hd : ∀ i, 0 < d i)
    (ansatz : List (VibrationalExcitation d)) :
    supTVD (Circuit.measure (uvccProposedCircuit ansatz) (refGroundBitstring d hd))
      (Circuit.measure (uvccGivensCircuit ansatz) (refGroundBitstring d hd)) = 0 :=
  supTVD_circuit_measure_eq_zero _ _ _
    (uvccProposedCircuit_eval_eq_givens ansatz (refGroundKet_mem_multiModePhysicalSubspace d hd)).1

/-! ### Benchmark Systems S-6 and S-8 (`main.tex:485-490, 535-542`) -/

/-- Basis sizes per mode for benchmark System S-6 (`main.tex:486`): 3 modes with 2 states each. -/
def systemS6Dims : Fin 3 → ℕ := ![2, 2, 2]

/-- Basis sizes per mode for benchmark System S-8 (`main.tex:486`): 3 modes with `(2, 2, 4)`
states. -/
def systemS8Dims : Fin 3 → ℕ := ![2, 2, 4]

/-- **System S-6 register and Hilbert-space dimensions (`main.tex:486`)**:
6 qubits, `2 ^ 6 = 64` computational basis states, `8` physical unary states (`7` excited). -/
theorem systemS6_dimensions :
    totalModeQubits systemS6Dims = 6 ∧
      Fintype.card {x : (Σ i : Fin 3, Fin (systemS6Dims i)) → Bool //
        IsMultiModeUnary systemS6Dims x} = 8 ∧
      2 ^ totalModeQubits systemS6Dims = 64 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · rw [card_multiModeUnary]; decide
  · decide

/-- **System S-8 register and Hilbert-space dimensions (`main.tex:486`)**:
8 qubits, `2 ^ 8 = 256` computational basis states, `16` physical unary states (`15` excited). -/
theorem systemS8_dimensions :
    totalModeQubits systemS8Dims = 8 ∧
      Fintype.card {x : (Σ i : Fin 3, Fin (systemS8Dims i)) → Bool //
        IsMultiModeUnary systemS8Dims x} = 16 ∧
      2 ^ totalModeQubits systemS8Dims = 256 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · rw [card_multiModeUnary]; decide
  · decide

/-- Helper constructing a single-mode excitation (`m = 1`) from ground level `0` to `dst ≠ 0`. -/
def mkSingleEx {M : ℕ} {d : Fin M → ℕ} (hd : ∀ i, 0 < d i) (i : Fin M) (dst : Fin (d i))
    (hne : (⟨0, hd i⟩ : Fin (d i)) ≠ dst) (θ : ℝ) : VibrationalExcitation d where
  level := 1
  hlevel := le_rfl
  modes := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  srcLevel := fun _ ↦ ⟨0, hd i⟩
  dstLevel := fun _ ↦ dst
  hdistinct := fun _ ↦ hne
  angle := θ

/-- Helper constructing a two-mode excitation (`m = 2`) on distinct modes `i₀ ≠ i₁`. -/
def mkDoubleEx {M : ℕ} {d : Fin M → ℕ} (hd : ∀ i, 0 < d i) (i₀ i₁ : Fin M) (hm : i₀ ≠ i₁)
    (dst₀ : Fin (d i₀)) (dst₁ : Fin (d i₁))
    (hne₀ : (⟨0, hd i₀⟩ : Fin (d i₀)) ≠ dst₀) (hne₁ : (⟨0, hd i₁⟩ : Fin (d i₁)) ≠ dst₁)
    (θ : ℝ) : VibrationalExcitation d where
  level := 2
  hlevel := by omega
  modes := ⟨fun j ↦ if j = 0 then i₀ else i₁, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all⟩
  srcLevel := fun j ↦ ⟨0, hd _⟩
  dstLevel := fun j ↦
    match j with
    | ⟨0, _⟩ => dst₀
    | ⟨1, _⟩ => dst₁
  hdistinct := fun j ↦ by
    fin_cases j
    · exact hne₀
    · exact hne₁
  angle := θ

/-- Helper constructing a three-mode excitation (`m = 3`) on all 3 modes of a 3-mode system. -/
def mkTripleEx {d : Fin 3 → ℕ} (hd : ∀ i, 0 < d i)
    (dst₀ : Fin (d 0)) (dst₁ : Fin (d 1)) (dst₂ : Fin (d 2))
    (hne₀ : (⟨0, hd 0⟩ : Fin (d 0)) ≠ dst₀) (hne₁ : (⟨0, hd 1⟩ : Fin (d 1)) ≠ dst₁)
    (hne₂ : (⟨0, hd 2⟩ : Fin (d 2)) ≠ dst₂) (θ : ℝ) : VibrationalExcitation d where
  level := 3
  hlevel := by omega
  modes := Function.Embedding.refl (Fin 3)
  srcLevel := fun j ↦ ⟨0, hd j⟩
  dstLevel := fun j ↦
    match j with
    | ⟨0, _⟩ => dst₀
    | ⟨1, _⟩ => dst₁
    | ⟨2, _⟩ => dst₂
  hdistinct := fun j ↦ by
    fin_cases j
    · exact hne₀
    · exact hne₁
    · exact hne₂
  angle := θ

/-- Positivity of mode dimensions for benchmark System S-6. -/
theorem systemS6Dims_pos (i : Fin 3) : 0 < systemS6Dims i := by
  fin_cases i <;> decide

/-- Positivity of mode dimensions for benchmark System S-8. -/
theorem systemS8Dims_pos (i : Fin 3) : 0 < systemS8Dims i := by
  fin_cases i <;> decide

/-- **Appendix A (`main.tex:538`) UVCCSDT excitation sequence for System S-6**:
angles `π * [7/8, 6/13, 1/12, 1/12, 1/12, 1/12, 1/12]` corresponding to states
`|111⟩, |101⟩, |110⟩, |011⟩, |100⟩, |010⟩, |001⟩` (ordered as `|n_2, n_1, n_0⟩`). -/
noncomputable def s6UVCCSDT : List (VibrationalExcitation systemS6Dims) :=
  [ mkTripleEx systemS6Dims_pos ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (by decide) (Real.pi * (7 / 8)),
    mkDoubleEx systemS6Dims_pos 0 2 (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (Real.pi * (6 / 13)),
    mkDoubleEx systemS6Dims_pos 1 2 (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (Real.pi / 12),
    mkDoubleEx systemS6Dims_pos 0 1 (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (Real.pi / 12),
    mkSingleEx systemS6Dims_pos 2 ⟨1, by decide⟩ (by decide) (Real.pi / 12),
    mkSingleEx systemS6Dims_pos 1 ⟨1, by decide⟩ (by decide) (Real.pi / 12),
    mkSingleEx systemS6Dims_pos 0 ⟨1, by decide⟩ (by decide) (Real.pi / 12) ]

/-- **Appendix A (`main.tex:539-541`) UVCCSDT excitation sequence for System S-8**:
angles `(π / 12) * [6, 9, 1, 11, 1, …, 1]` corresponding to the 15 excited states of
`systemS8Dims = ![2, 2, 4]` (with mode `M_2` carrying the 4-level index listed first in
`|n_2, n_1, n_0⟩`). -/
noncomputable def s8UVCCSDT : List (VibrationalExcitation systemS8Dims) :=
  [ mkTripleEx systemS8Dims_pos ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (by decide) (Real.pi * 6 / 12),
    mkTripleEx systemS8Dims_pos ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      (by decide) (by decide) (by decide) (Real.pi * 9 / 12),
    mkTripleEx systemS8Dims_pos ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide) (Real.pi / 12),
    mkDoubleEx systemS8Dims_pos 0 2 (by decide) ⟨1, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (Real.pi * 11 / 12),
    mkDoubleEx systemS8Dims_pos 0 2 (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
      (by decide) (by decide) (Real.pi / 12),
    mkDoubleEx systemS8Dims_pos 0 2 (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (Real.pi / 12),
    mkDoubleEx systemS8Dims_pos 1 2 (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (Real.pi / 12),
    mkDoubleEx systemS8Dims_pos 1 2 (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
      (by decide) (by decide) (Real.pi / 12),
    mkDoubleEx systemS8Dims_pos 1 2 (by decide) ⟨1, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (Real.pi / 12),
    mkDoubleEx systemS8Dims_pos 0 1 (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (Real.pi / 12),
    mkSingleEx systemS8Dims_pos 0 ⟨1, by decide⟩ (by decide) (Real.pi / 12),
    mkSingleEx systemS8Dims_pos 1 ⟨1, by decide⟩ (by decide) (Real.pi / 12),
    mkSingleEx systemS8Dims_pos 2 ⟨3, by decide⟩ (by decide) (Real.pi / 12),
    mkSingleEx systemS8Dims_pos 2 ⟨2, by decide⟩ (by decide) (Real.pi / 12),
    mkSingleEx systemS8Dims_pos 2 ⟨1, by decide⟩ (by decide) (Real.pi / 12) ]

/-- **System S-6 UVCCSDT verification**: all 7 excitations satisfy exact noiseless equivalence
(`supTVD = 0`), with unoptimized CNOT count dropping from `96` (Givens) to `80` (proposed) —
saving `16` CNOT gates on the triple excitation. -/
theorem s6UVCCSDT_correct_and_cnot_savings :
    s6UVCCSDT.length = 7 ∧
      supTVD (Circuit.measure (uvccProposedCircuit s6UVCCSDT)
          (refGroundBitstring systemS6Dims systemS6Dims_pos))
        (Circuit.measure (uvccGivensCircuit s6UVCCSDT)
          (refGroundBitstring systemS6Dims systemS6Dims_pos)) = 0 ∧
      cnotCount (uvccProposedCircuit s6UVCCSDT) = 80 ∧
      cnotCount (uvccGivensCircuit s6UVCCSDT) = 96 := by
  refine ⟨rfl, uvccProposedCircuit_supTVD_eq_zero systemS6Dims_pos s6UVCCSDT, ?_, ?_⟩
  · have hv := proposedExpCNOT_values
    simp only [uvccProposedCircuit, s6UVCCSDT, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cnotCount_append, VibrationalExcitation.cnotCount_proposedCircuit,
      mkTripleEx, mkDoubleEx, mkSingleEx]
    omega
  · have hv := givensExpCNOT_values
    simp only [uvccGivensCircuit, s6UVCCSDT, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cnotCount_append, VibrationalExcitation.cnotCount_givensCircuit,
      mkTripleEx, mkDoubleEx, mkSingleEx]
    omega

/-- **System S-8 UVCCSDT verification**: all 15 excitations satisfy exact noiseless equivalence
(`supTVD = 0`), with unoptimized CNOT count dropping from `244` (Givens) to `196` (proposed) —
saving `48` CNOT gates across the three triple excitations. -/
theorem s8UVCCSDT_correct_and_cnot_savings :
    s8UVCCSDT.length = 15 ∧
      supTVD (Circuit.measure (uvccProposedCircuit s8UVCCSDT)
          (refGroundBitstring systemS8Dims systemS8Dims_pos))
        (Circuit.measure (uvccGivensCircuit s8UVCCSDT)
          (refGroundBitstring systemS8Dims systemS8Dims_pos)) = 0 ∧
      cnotCount (uvccProposedCircuit s8UVCCSDT) = 196 ∧
      cnotCount (uvccGivensCircuit s8UVCCSDT) = 244 := by
  refine ⟨rfl, uvccProposedCircuit_supTVD_eq_zero systemS8Dims_pos s8UVCCSDT, ?_, ?_⟩
  · have hv := proposedExpCNOT_values
    simp only [uvccProposedCircuit, s8UVCCSDT, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cnotCount_append, VibrationalExcitation.cnotCount_proposedCircuit,
      mkTripleEx, mkDoubleEx, mkSingleEx]
    omega
  · have hv := givensExpCNOT_values
    simp only [uvccGivensCircuit, s8UVCCSDT, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cnotCount_append, VibrationalExcitation.cnotCount_givensCircuit,
      mkTripleEx, mkDoubleEx, mkSingleEx]
    omega

/-! ### Joint non-degenerate non-vacuity witness (`m = 3`, `θ = π / 4`) -/

/-- **Non-degenerate joint non-vacuity witness** at `m = 3` (triple excitation, Fig. `fig:example`)
and `θ = π / 4`: exhibits a normalized physical superposition `ψ ∈ physicalSubspace 3`
(`ψ = (1 / √2) |g_3⟩ + (1 / √2) |e_3⟩`) where:
- `proposedFullCircuit 3 _ (π / 4)` uses only single-qubit and CNOT gates with strictly fewer
  CNOTs (`26 < 42`) than `givensFullCircuit 3 _ (π / 4)`;
- `proposedFullCircuit` reproduces `excitationUnitary 3 (π / 4)` exactly on `ψ` (yielding
  `supTVD = 0` on measurement);
- yet `proposedUnitary 3 _ (π / 4) ≠ excitationUnitary 3 (π / 4)` on the full `64`-dimensional
  Hilbert space (confirming the genuine subspace restriction of `main.tex:369`). -/
theorem nonvacuity_witness_m3 :
    let hm : 1 ≤ 3 := by omega
    let θ : ℝ := Real.pi / 4
    let ψ : Qubits 6 :=
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • groundKet 3 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • excitedKet 3
    ψ ∈ physicalSubspace 3 ∧
      ‖ψ‖ = 1 ∧
      IsSingleQubitOrCNOTCircuit (proposedFullCircuit 3 hm θ) ∧
      cnotCount (proposedFullCircuit 3 hm θ) = 26 ∧
      cnotCount (givensFullCircuit 3 hm θ) = 42 ∧
      Circuit.eval (proposedFullCircuit 3 hm θ) ψ = unitaryEquiv (excitationUnitary 3 θ) ψ ∧
      proposedUnitary 3 hm θ ≠ excitationUnitary 3 θ := by
  intro hm θ ψ
  have hmemG : groundKet 3 ∈ physicalSubspace 3 := by
    rw [groundKet_eq]
    refine ket_mem_physicalSubspace fun j h ↦ ?_
    simp [groundBitstring_apply] at h
  have hmemE : excitedKet 3 ∈ physicalSubspace 3 := by
    rw [excitedKet_eq]
    refine ket_mem_physicalSubspace fun j h ↦ ?_
    have h1 : (2 * j.1) % 2 = 0 := by omega
    simp [excitedBitstring_apply, h1] at h
  have hmemψ : ψ ∈ physicalSubspace 3 :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hmemG) (Submodule.smul_mem _ _ hmemE)
  have hnormψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      have hne : groundBitstring 3 ≠ excitedBitstring 3 := groundBitstring_ne_excitedBitstring hm
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_add (groundBitstring 3) (excitedBitstring 3) hne]
      · simp only [ψ, groundKet_eq, excitedKet_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, ket_apply, hne, hne.symm, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · intro x _ hx
        simp [ψ, groundKet_eq, excitedKet_eq, ket_apply, hx.1, hx.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnn : 0 ≤ ‖ψ‖ := norm_nonneg ψ
    nlinarith
  have hsin : Real.sin θ ≠ 0 := by
    simp only [θ, Real.sin_pi_div_four]
    positivity
  refine ⟨hmemψ, hnormψ, isSingleQubitOrCNOT_proposedFullCircuit 3 hm θ, ?_, ?_,
    proposedFullCircuit_eval_eq_on_physicalSubspace hm θ hmemψ,
    proposedUnitary_ne_excitationUnitary_of_two_le (by omega) hsin⟩
  · rw [cnotCount_proposedFullCircuit]; decide
  · rw [cnotCount_givensFullCircuit]; decide

end Papers.arxiv_2412_03955
