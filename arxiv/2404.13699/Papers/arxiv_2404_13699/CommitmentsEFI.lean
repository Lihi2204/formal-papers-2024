module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.Defs
import Papers.arxiv_2404_13699.QuantumGadgets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EFI Pairs and Canonical Quantum Bit Commitments

This module proves the three results from Section 2.4 of Malavolta, Morimae, Walter, and Yamakawa,
*"Exponential Quantum One-Wayness and EFI Pairs"* (`arXiv:2404.13699`), unconditionally under
standard Lean axioms:

1. `exists_efiPair_iff_exists_compHiding_statBinding` (`lem:com_to_EFI`, `main.tex:1190`):
   EFI pairs exist if and only if there exists a canonical quantum bit commitment scheme that is
   computationally hiding and statistically `(1 - 1 / poly(λ))`-binding.
2. `flavor_conversion` (`lem:flavor_conversion`, `main.tex:1198`):
   flavor conversion for canonical quantum bit commitments, turning a statistically `ε`-hiding and
   computationally binding scheme into a computationally hiding and statistically `√ε`-binding
   scheme.
3. `exists_efiPair_of_statHiding_compBinding` (`cor:com_to_EFI`, `main.tex:1204`):
   if there exists a canonical quantum bit commitment scheme that is statistically
   `(1 - 1 / poly(λ))`-hiding and computationally binding, then EFI pairs exist.

## Main results

* `Papers.arxiv_2404_13699.exists_efiPair_iff_exists_compHiding_statBinding`
* `Papers.arxiv_2404_13699.flavor_conversion`
* `Papers.arxiv_2404_13699.exists_efiPair_of_statHiding_compBinding`
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder

/-! ### Lemma 1 (`lem:com_to_EFI`): EFI Pairs ↔ Comp-Hiding, Stat-Binding Commitments -/

/-- Lemma 1 (`lem:com_to_EFI`, `main.tex:1190`): EFI pairs exist if and only if there exists a
canonical quantum bit commitment scheme that is computationally hiding and statistically
`(1 - 1 / poly(λ))`-binding. -/
theorem exists_efiPair_iff_exists_compHiding_statBinding :
    Nonempty EFIPair ↔
      ∃ C : CanonicalBitCommitment, C.IsCompHiding ∧
        ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ (∀ n, 0 < p n) ∧
          C.IsStatBindingEps (fun n => 1 - 1 / (p n : ℝ)) := by
  constructor
  · rintro ⟨E⟩
    let C : CanonicalBitCommitment :=
      { cWires := E.stateWires
        rWires := E.ancWires
        cWires_poly := E.stateWires_poly
        rWires_poly := E.ancWires_poly
        Q := E.gen
        Q_wires := E.gen_wires }
    have hC_state (b : Bool) (n : ℕ) : C.commitState b n = E.state b n := by
      rw [C.commitState_eq_reindex, E.state_eq_reindex]
    have hHide : C.IsCompHiding := by
      intro A
      obtain ⟨ε, hε, hev⟩ := E.compIndistinguishable A
      refine ⟨ε, hε, ?_⟩
      filter_upwards [hev] with n hn
      rw [hC_state false n, hC_state true n]
      simpa only [← E.state_eq_reindex] using hn
    obtain ⟨p, hp_poly, hp_pos, hfar⟩ := E.statisticallyFar
    let p' : ℕ → ℕ := fun n => 2 * (p n * p n)
    have hp'_poly : PolynomiallyBounded p' :=
      (PolynomiallyBounded.const 2).mul (hp_poly.mul hp_poly)
    have hp'_pos : ∀ n, 0 < p' n := fun n =>
      Nat.mul_pos (by omega) (Nat.mul_pos (hp_pos n) (hp_pos n))
    refine ⟨C, hHide, p', hp'_poly, hp'_pos, ?_⟩
    rw [CanonicalBitCommitment.isStatBindingEps_iff_rootFidelity]
    filter_upwards [hfar] with n hn
    rw [← E.state_eq_reindex false n, ← E.state_eq_reindex true n] at hn
    rw [hC_state false n, hC_state true n]
    have hf := traceDistance_le_sqrt_one_sub_rootFidelity_sq
      (E.isDensityMatrix_state false n) (E.isDensityMatrix_state true n)
    set rf : ℝ := rootFidelity (E.state false n) (E.state true n)
    have hrf_nn : 0 ≤ rf := rootFidelity_nonneg _ _
    have hp_real_pos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast hp_pos n
    have hp_ge1 : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp_pos n
    have hinv_le : 1 / (p n : ℝ) ≤ Real.sqrt (1 - rf ^ 2) := hn.trans hf
    have hsub_nn : 0 ≤ 1 - rf ^ 2 := by
      by_contra hlt
      push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hinv_le
      have : (0 : ℝ) < 1 / (p n : ℝ) := by positivity
      linarith
    have hsq : (1 / (p n : ℝ)) ^ 2 ≤ 1 - rf ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hinv_le 2
      rwa [Real.sq_sqrt hsub_nn] at h1
    have hrf_sq : rf ^ 2 ≤ (1 - 1 / (p' n : ℝ)) ^ 2 := by
      have hp'_cast : (p' n : ℝ) = 2 * (p n : ℝ) ^ 2 := by
        dsimp only [p']; push_cast; ring
      rw [hp'_cast]
      have h1 : (1 - 1 / (2 * (p n : ℝ) ^ 2)) ^ 2 =
          1 - 1 / (p n : ℝ) ^ 2 + (1 / (2 * (p n : ℝ) ^ 2)) ^ 2 := by ring
      have h2 : (1 / (p n : ℝ)) ^ 2 = 1 / (p n : ℝ) ^ 2 := by ring
      have h3 : 0 ≤ (1 / (2 * (p n : ℝ) ^ 2)) ^ 2 := sq_nonneg _
      linarith
    have hrhs_nn : 0 ≤ 1 - 1 / (p' n : ℝ) := by
      have : (1 : ℝ) ≤ (p' n : ℝ) := by exact_mod_cast hp'_pos n
      rw [sub_nonneg, div_le_one (by positivity)]; exact this
    nlinarith
  · rintro ⟨C, hHide, p, hp_poly, hp_pos, hBind⟩
    have hrf := (C.isStatBindingEps_iff_rootFidelity _).mp hBind
    refine ⟨{
      stateWires := C.cWires
      ancWires := C.rWires
      stateWires_poly := C.cWires_poly
      ancWires_poly := C.rWires_poly
      gen := C.Q
      gen_wires := C.Q_wires
      statisticallyFar := by
        refine ⟨p, hp_poly, hp_pos, ?_⟩
        filter_upwards [hrf] with n hn
        have h1 := one_sub_rootFidelity_le_traceDistance
          (C.isDensityMatrix_commitState false n) (C.isDensityMatrix_commitState true n)
        rw [← C.commitState_eq_reindex false n, ← C.commitState_eq_reindex true n]
        linarith
      compIndistinguishable := by
        intro A
        obtain ⟨ε, hε, hev⟩ := hHide A
        refine ⟨ε, hε, ?_⟩
        filter_upwards [hev] with n hn
        rw [← C.commitState_eq_reindex false n, ← C.commitState_eq_reindex true n]
        exact hn }⟩

/-! ### Lemma 2 (`lem:flavor_conversion`): Flavor Conversion for Canonical Commitments -/

section FlavorConversion

/-- Wire map embedding `(C, R)` of `C` into `(B, R, C, anc)` of the dual commitment:
wire `i < c` (register `C`) goes to `1 + r + i`, and wire `c + j` (register `R`) goes to `1 + j`. -/
private def dualEmbed (c r i : ℕ) : ℕ :=
  if i < c then 1 + r + i else 1 + (i - c)

private lemma dualEmbed_lt {c r i : ℕ} (hi : i < c + r) :
    dualEmbed c r i < (1 + r) + (c + 1) := by
  dsimp only [dualEmbed]; split_ifs <;> omega

private lemma dualEmbed_ne_zero (c r i : ℕ) : dualEmbed c r i ≠ 0 := by
  dsimp only [dualEmbed]; split_ifs <;> omega

private lemma dualEmbed_ne_anc {c r i : ℕ} (hi : i < c + r) :
    dualEmbed c r i ≠ 1 + r + c := by
  dsimp only [dualEmbed]; split_ifs <;> omega

private lemma dualEmbed_inj {c r i j : ℕ} (hi : i < c + r) (hj : j < c + r)
    (heq : dualEmbed c r i = dualEmbed c r j) : i = j := by
  dsimp only [dualEmbed] at heq
  split_ifs at heq <;> omega

private def dualEmbedEmb (c r : ℕ) : Fin (c + r) ↪ Fin ((1 + r) + (c + 1)) where
  toFun i := ⟨dualEmbed c r i.1, dualEmbed_lt i.2⟩
  inj' i j h := Fin.ext (dualEmbed_inj i.2 j.2 (congrArg Fin.val h))

private def dualEmbedFin (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) :
    Fin ((C.Q b).wires n) ↪ Fin ((1 + C.rWires n) + (C.cWires n + 1)) :=
  (finCongr (C.Q_wires b n)).toEmbedding.trans (dualEmbedEmb (C.cWires n) (C.rWires n))

/-- Gate list for the flavor-converted commitment `Q'_b(1^n)` on `(1 + r) + (c + 1)` qubits. -/
private def dualGates (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) : List QGateCode :=
  let c := C.cWires n
  let r := C.rWires n
  let anc := 1 + r + c
  let g0 := ((C.Q false).gates n).map (QGateCode.mapWires (dualEmbed c r))
  let g1 := ((C.Q true).gates n).map (QGateCode.mapWires (dualEmbed c r))
  [QGateCode.hadamard 0, QGateCode.not 0] ++
    QGateCode.controlList 0 anc g0 ++
    [QGateCode.not 0] ++
    QGateCode.controlList 0 anc g1 ++
    (if b then pauliZGate 0 else [])

private lemma computableInPolyTime_dualEmbed (C : CanonicalBitCommitment) :
    ComputableInPolyTime (fun p : ℕ × ℕ => dualEmbed (C.cWires p.1) (C.rWires p.1) p.2)
      (encPair encUnary encUnary) encUnary := by
  have hfst : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hsnd : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < C.cWires p.1))
      (encPair encUnary encUnary) encBool := by
    have hsub : ComputableInPolyTime (fun p : ℕ × ℕ => C.cWires p.1 - p.2)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_sub' (C.cWires_poly.comp hfst) hsnd
    have hbne : ComputableInPolyTime (fun p : ℕ × ℕ => (C.cWires p.1 - p.2) != 0)
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.bne hsub (ComputableInPolyTime.const 0)
    have heq : (fun p : ℕ × ℕ => (C.cWires p.1 - p.2) != 0) =
        (fun p : ℕ × ℕ => decide (p.2 < C.cWires p.1)) := by
      funext p
      by_cases h : p.2 < C.cWires p.1
      · have hne : C.cWires p.1 - p.2 ≠ 0 := by omega
        simp [h, bne_iff_ne, hne]
      · have hz : C.cWires p.1 - p.2 = 0 := by omega
        simp [h, hz]
    exact heq ▸ hbne
  have hthen : ComputableInPolyTime (fun p : ℕ × ℕ => 1 + C.rWires p.1 + p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) (C.rWires_poly.comp hfst))
      hsnd
  have helse : ComputableInPolyTime (fun p : ℕ × ℕ => 1 + (p.2 - C.cWires p.1))
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_sub' hsnd (C.cWires_poly.comp hfst))
  have hite := ComputableInPolyTime.ite' hcond hthen helse
  have heq : (fun p : ℕ × ℕ =>
      if decide (p.2 < C.cWires p.1) = true then 1 + C.rWires p.1 + p.2
      else 1 + (p.2 - C.cWires p.1)) =
      (fun p : ℕ × ℕ => dualEmbed (C.cWires p.1) (C.rWires p.1) p.2) := by
    funext p
    by_cases h : p.2 < C.cWires p.1 <;> simp [dualEmbed, h]
  exact heq ▸ hite

private lemma computableInPolyTime_dualGates (C : CanonicalBitCommitment) (b : Bool) :
    ComputableInPolyTime (dualGates C b) encUnary (encList encQGateCode) := by
  have hanc : ComputableInPolyTime (fun n => 1 + C.rWires n + C.cWires n) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) C.rWires_poly) C.cWires_poly
  have hg (b' : Bool) :
      ComputableInPolyTime
        (fun n => ((C.Q b').gates n).map
          (QGateCode.mapWires (dualEmbed (C.cWires n) (C.rWires n))))
        encUnary (encList encQGateCode) :=
    computableInPolyTime_mapWires (computableInPolyTime_dualEmbed C) (C.Q b').gates_poly
  have hc (b' : Bool) :=
    computableInPolyTime_controlList (ComputableInPolyTime.const 0) hanc (hg b')
  have hconst (l : List QGateCode) :
      ComputableInPolyTime (fun _ : ℕ => l) encUnary (encList encQGateCode) :=
    ComputableInPolyTime.const l
  have ha1 := (ComputableInPolyTime.listAppend encQGateCode).comp
    ((hconst [QGateCode.hadamard 0, QGateCode.not 0]).pair (hc false))
  have ha2 := (ComputableInPolyTime.listAppend encQGateCode).comp
    (ha1.pair (hconst [QGateCode.not 0]))
  have ha3 := (ComputableInPolyTime.listAppend encQGateCode).comp (ha2.pair (hc true))
  exact (ComputableInPolyTime.listAppend encQGateCode).comp
    (ha3.pair (hconst (if b then pauliZGate 0 else [])))

private lemma dualMapped_wf (C : CanonicalBitCommitment) (b' : Bool) (n : ℕ) :
    ∀ g ∈ ((C.Q b').gates n).map (QGateCode.mapWires (dualEmbed (C.cWires n) (C.rWires n))),
      g.WellFormed ((1 + C.rWires n) + (C.cWires n + 1)) := by
  intro g hg; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact QGateCode.wellFormed_mapWires (fun _ hi => dualEmbed_lt hi)
    (fun _ hi _ hj heq => dualEmbed_inj hi hj heq) ((C.Q_wires b' n) ▸ (C.Q b').wellFormed n g' hg')

private lemma dualMapped_ne0 (C : CanonicalBitCommitment) (b' : Bool) (n : ℕ) :
    ∀ g ∈ ((C.Q b').gates n).map (QGateCode.mapWires (dualEmbed (C.cWires n) (C.rWires n))),
      0 ∉ g.wires := by
  intro g hg h0; obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
  rw [QGateCode.wires_mapWires, List.mem_map] at h0; obtain ⟨i, _, hi⟩ := h0
  exact dualEmbed_ne_zero _ _ i hi

private lemma dualMapped_neAnc (C : CanonicalBitCommitment) (b' : Bool) (n : ℕ) :
    ∀ g ∈ ((C.Q b').gates n).map (QGateCode.mapWires (dualEmbed (C.cWires n) (C.rWires n))),
      (1 + C.rWires n + C.cWires n) ∉ g.wires := by
  intro g hg ha; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  rw [QGateCode.wires_mapWires, List.mem_map] at ha; obtain ⟨i, hi_mem, hi_eq⟩ := ha
  exact dualEmbed_ne_anc (QGateCode.mem_wires_lt_of_wellFormed
    ((C.Q_wires b' n) ▸ (C.Q b').wellFormed n g' hg') hi_mem) hi_eq

private lemma wellFormed_dualGates (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) :
    ∀ g ∈ dualGates C b n, g.WellFormed ((1 + C.rWires n) + (C.cWires n + 1)) := by
  intro g hg
  simp only [dualGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((((rfl | rfl) | hg) | rfl) | hg) | hg
  · exact QGateCode.wellFormed_hadamard (by omega)
  · exact QGateCode.wellFormed_not (by omega)
  · exact QGateCode.wellFormed_controlList (by omega) (by omega) (by omega)
      (dualMapped_wf C false n) (dualMapped_ne0 C false n) (dualMapped_neAnc C false n) g hg
  · exact QGateCode.wellFormed_not (by omega)
  · exact QGateCode.wellFormed_controlList (by omega) (by omega) (by omega)
      (dualMapped_wf C true n) (dualMapped_ne0 C true n) (dualMapped_neAnc C true n) g hg
  · cases b
    · simp at hg
    · exact wellFormed_pauliZGate (by omega) g hg

/-- Flavor-converted canonical bit commitment scheme `C'` from `C`. -/
private abbrev dualCommit (C : CanonicalBitCommitment) : CanonicalBitCommitment where
  cWires := fun n => 1 + C.rWires n
  rWires := fun n => C.cWires n + 1
  cWires_poly := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) C.rWires_poly
  rWires_poly := ComputableInPolyTime.unary_add' C.cWires_poly (ComputableInPolyTime.const 1)
  Q := fun b =>
    { wires := fun n => (1 + C.rWires n) + (C.cWires n + 1)
      gates := dualGates C b
      wires_poly := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) C.rWires_poly)
        (ComputableInPolyTime.unary_add' C.cWires_poly (ComputableInPolyTime.const 1))
      gates_poly := computableInPolyTime_dualGates C b
      wellFormed := wellFormed_dualGates C b }
  Q_wires := fun _ _ => rfl

/-- Exact basis-amplitude formula for the flavor-converted commitment pure state `Q'_b|0⟩`. -/
private lemma dualCommit_commitPure_apply (C : CanonicalBitCommitment) (b : Bool) (n : ℕ)
    (x : Fin ((1 + C.rWires n) + (C.cWires n + 1)) → Bool) :
    ((dualCommit C).commitPure b n).ofLp x =
      if x ⟨1 + C.rWires n + C.cWires n, by omega⟩ = true then 0
      else if x ⟨0, by omega⟩ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (C.commitPure false n).ofLp (x ∘ dualEmbedEmb (C.cWires n) (C.rWires n))
      else
        (if b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (C.commitPure true n).ofLp (x ∘ dualEmbedEmb (C.cWires n) (C.rWires n)) := by
  let c := C.cWires n
  let r := C.rWires n
  let N := (1 + r) + (c + 1)
  let anc := 1 + r + c
  let g0 := ((C.Q false).gates n).map (QGateCode.mapWires (dualEmbed c r))
  let g1 := ((C.Q true).gates n).map (QGateCode.mapWires (dualEmbed c r))
  have hmap_wf (b' : Bool) := dualMapped_wf C b' n
  have hmap_ne0 (b' : Bool) := dualMapped_ne0 C b' n
  have hmap_neAnc (b' : Bool) := dualMapped_neAnc C b' n
  have hlin_smul (gs : List QGateCode) (s : ℂ) (ψ : Qubits N) :
      QGateCode.eval N gs (s • ψ) = s • QGateCode.eval N gs ψ := by
    rw [QGateCode.eval_eq_unitaryEquiv, map_smul, ← QGateCode.eval_eq_unitaryEquiv]
  have hlin_add (gs : List QGateCode) (ψ φ : Qubits N) :
      QGateCode.eval N gs (ψ + φ) = QGateCode.eval N gs ψ + QGateCode.eval N gs φ := by
    rw [QGateCode.eval_eq_unitaryEquiv, map_add, ← QGateCode.eval_eq_unitaryEquiv,
      ← QGateCode.eval_eq_unitaryEquiv]
  have h0_lt : 0 < N := by omega
  have hanc_lt : anc < N := by omega
  have h0_ne_anc : (0 : ℕ) ≠ anc := by omega
  let z0 : Fin N → Bool := fun _ => false
  let z1 : Fin N → Bool := Function.update z0 ⟨0, h0_lt⟩ true
  have hglue_not0 (b' : Bool) (z : Fin ((C.Q b').wires n) → Bool) (bg : Fin N → Bool) :
      glue (dualEmbedFin C b' n) z bg ⟨0, h0_lt⟩ = bg ⟨0, h0_lt⟩ :=
    glue_of_not _ _ _ fun i hi => dualEmbed_ne_zero c r i.1 (congrArg Fin.val hi)
  have hglue_notAnc (b' : Bool) (z : Fin ((C.Q b').wires n) → Bool) (bg : Fin N → Bool) :
      glue (dualEmbedFin C b' n) z bg ⟨anc, hanc_lt⟩ = bg ⟨anc, hanc_lt⟩ :=
    glue_of_not _ _ _ fun i hi =>
      dualEmbed_ne_anc (by have := C.Q_wires b' n; have := i.2; omega) (congrArg Fin.val hi)
  have hupd_glue (b' : Bool) (z : Fin ((C.Q b').wires n) → Bool) :
      Function.update (glue (dualEmbedFin C b' n) z z1) ⟨0, h0_lt⟩ false =
        glue (dualEmbedFin C b' n) z z0 := by
    funext i
    by_cases hi0 : i = ⟨0, h0_lt⟩
    · subst hi0; rw [Function.update_self, hglue_not0]
    · rw [Function.update_of_ne hi0]
      by_cases hmem : ∃ j, dualEmbedFin C b' n j = i
      · obtain ⟨j, rfl⟩ := hmem; rw [glue_apply_emb, glue_apply_emb]
      · push Not at hmem
        rw [glue_of_not _ _ _ hmem, glue_of_not _ _ _ hmem]
        exact Function.update_of_ne hi0 true z0
  have heval_eq :
      ((dualCommit C).commitPure b n) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ((∑ z : Fin ((C.Q false).wires n) → Bool,
              ((C.Q false).evalState n).ofLp z • ket (glue (dualEmbedFin C false n) z z0)) +
          (if b then (-1 : ℂ) else 1) •
            (∑ z : Fin ((C.Q true).wires n) → Bool,
              ((C.Q true).evalState n).ofLp z • ket (glue (dualEmbedFin C true n) z z1))) := by
    have hcomm : (dualCommit C).commitPure b n =
        QGateCode.eval N (dualGates C b n) (ket z0) := by
      ext y
      rw [CanonicalBitCommitment.commitPure_apply, UniformQPTCircuit.evalState_eq]
      rfl
    rw [hcomm]
    have hsplit : dualGates C b n =
        [QGateCode.hadamard 0] ++ [QGateCode.not 0] ++ QGateCode.controlList 0 anc g0 ++
        [QGateCode.not 0] ++ QGateCode.controlList 0 anc g1 ++
        (if b then pauliZGate 0 else []) := by
      simp only [dualGates, g0, g1, c, r, anc, List.cons_append, List.nil_append, List.append_assoc]
    rw [hsplit, QGateCode.eval_append, QGateCode.eval_append, QGateCode.eval_append,
      QGateCode.eval_append, QGateCode.eval_append]
    -- Step 1: Hadamard 0 on |0...0⟩
    rw [QGateCode.eval_hadamard_ket h0_lt z0]
    have hz0_upd : Function.update z0 ⟨0, h0_lt⟩ false = z0 := by
      funext i; by_cases h : i = ⟨0, h0_lt⟩ <;> simp [z0, h]
    simp only [z0, Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [hz0_upd]
    -- Step 2: NOT 0
    have hz1_not : Function.update z1 ⟨0, h0_lt⟩ (!z1 ⟨0, h0_lt⟩) = z0 := by
      funext i
      by_cases h : i = ⟨0, h0_lt⟩
      · subst h; simp [z1, z0]
      · rw [Function.update_of_ne h]; exact Function.update_of_ne h true z0
    have hz0_not : Function.update z0 ⟨0, h0_lt⟩ (!z0 ⟨0, h0_lt⟩) = z1 := by
      funext i
      by_cases h : i = ⟨0, h0_lt⟩
      · subst h; simp [z1, z0]
      · rw [Function.update_of_ne h]; exact (Function.update_of_ne h true z0).symm
    have hstep12 :
        QGateCode.eval N [QGateCode.not 0]
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket z0 + ket z1)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket z1 + ket z0) := by
      rw [hlin_smul, hlin_add, QGateCode.eval_not_ket h0_lt, QGateCode.eval_not_ket h0_lt,
        hz0_not, hz1_not]
    rw [hstep12]
    -- Step 3: controlList 0 anc g0
    have hz1_anc : z1 ⟨anc, hanc_lt⟩ = false := by
      dsimp only [z1]
      rw [Function.update_of_ne (fun h => h0_ne_anc.symm (congrArg Fin.val h))]
    have hstep3 :
        QGateCode.eval N (QGateCode.controlList 0 anc g0)
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket z1 + ket z0)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ((∑ z : Fin ((C.Q false).wires n) → Bool,
              ((C.Q false).evalState n).ofLp z • ket (glue (dualEmbedFin C false n) z z1)) +
            ket z0) := by
      rw [hlin_smul, hlin_add,
        QGateCode.eval_controlList_ket h0_lt hanc_lt h0_ne_anc (hmap_wf false) (hmap_ne0 false)
          (hmap_neAnc false) z1 hz1_anc,
        QGateCode.eval_controlList_ket h0_lt hanc_lt h0_ne_anc (hmap_wf false) (hmap_ne0 false)
          (hmap_neAnc false) z0 rfl]
      simp only [z1, Function.update_self, ↓reduceIte, z0, Bool.false_eq_true]
      rw [QGateCode.eval_mapWires_ket (dualEmbedFin C false n) (dualEmbed c r) (fun _ => rfl)
        ((C.Q false).wellFormed n)]
      have hz1_comp : z1 ∘ dualEmbedFin C false n = fun _ => false := by
        funext i
        have hne : dualEmbedFin C false n i ≠ ⟨0, h0_lt⟩ := fun h =>
          dualEmbed_ne_zero c r i.1 (congrArg Fin.val h)
        exact Function.update_of_ne hne true z0
      rw [hz1_comp, ← UniformQPTCircuit.evalState_eq]
    rw [hstep3]
    -- Step 4: NOT 0
    have hstep4 :
        QGateCode.eval N [QGateCode.not 0]
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            ((∑ z : Fin ((C.Q false).wires n) → Bool,
                ((C.Q false).evalState n).ofLp z • ket (glue (dualEmbedFin C false n) z z1)) +
              ket z0)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ((∑ z : Fin ((C.Q false).wires n) → Bool,
              ((C.Q false).evalState n).ofLp z • ket (glue (dualEmbedFin C false n) z z0)) +
            ket z1) := by
      rw [hlin_smul, hlin_add, QGateCode.eval_not_ket h0_lt z0, hz0_not]
      congr 1; congr 1
      rw [QGateCode.eval_eq_unitaryEquiv, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← QGateCode.eval_eq_unitaryEquiv, hlin_smul, QGateCode.eval_not_ket h0_lt, hglue_not0]
      simp only [z1, Function.update_self, Bool.not_true]
      rw [hupd_glue false z]
    rw [hstep4]
    -- Step 5: controlList 0 anc g1
    have hstep5 :
        QGateCode.eval N (QGateCode.controlList 0 anc g1)
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            ((∑ z : Fin ((C.Q false).wires n) → Bool,
                ((C.Q false).evalState n).ofLp z • ket (glue (dualEmbedFin C false n) z z0)) +
              ket z1)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ((∑ z : Fin ((C.Q false).wires n) → Bool,
              ((C.Q false).evalState n).ofLp z • ket (glue (dualEmbedFin C false n) z z0)) +
            ∑ z : Fin ((C.Q true).wires n) → Bool,
              ((C.Q true).evalState n).ofLp z • ket (glue (dualEmbedFin C true n) z z1)) := by
      rw [hlin_smul, hlin_add,
        QGateCode.eval_controlList_ket h0_lt hanc_lt h0_ne_anc (hmap_wf true) (hmap_ne0 true)
          (hmap_neAnc true) z1 hz1_anc]
      congr 1; congr 1
      · rw [QGateCode.eval_eq_unitaryEquiv, map_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← QGateCode.eval_eq_unitaryEquiv, hlin_smul,
          QGateCode.eval_controlList_ket h0_lt hanc_lt h0_ne_anc (hmap_wf true)
            (hmap_ne0 true) (hmap_neAnc true) _ (by rw [hglue_notAnc]), hglue_not0]
        simp [z0]
      · simp only [z1, Function.update_self, ↓reduceIte]
        rw [QGateCode.eval_mapWires_ket (dualEmbedFin C true n) (dualEmbed c r) (fun _ => rfl)
          ((C.Q true).wellFormed n)]
        have hz1_comp1 : z1 ∘ dualEmbedFin C true n = fun _ => false := by
          funext i
          have hne : dualEmbedFin C true n i ≠ ⟨0, h0_lt⟩ := fun h =>
            dualEmbed_ne_zero c r i.1 (congrArg Fin.val h)
          exact Function.update_of_ne hne true z0
        rw [hz1_comp1, ← UniformQPTCircuit.evalState_eq]
    rw [hstep5]
    -- Step 6: optional pauliZGate 0
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]; rw [QGateCode.eval_nil]
    · simp only [↓reduceIte]
      rw [hlin_smul, hlin_add]
      congr 1; congr 1
      · rw [QGateCode.eval_eq_unitaryEquiv, map_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← QGateCode.eval_eq_unitaryEquiv, hlin_smul, eval_pauliZGate_ket h0_lt, hglue_not0]
        simp [z0]
      · rw [QGateCode.eval_eq_unitaryEquiv, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← QGateCode.eval_eq_unitaryEquiv, hlin_smul, eval_pauliZGate_ket h0_lt, hglue_not0]
        simp [z1, smul_smul]
  rw [heval_eq]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sum, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsum_eval (b' : Bool) (bg : Fin N → Bool) (hbg_anc : bg ⟨anc, hanc_lt⟩ = false) :
      (∑ z : Fin ((C.Q b').wires n) → Bool,
        if x = glue (dualEmbedFin C b' n) z bg then ((C.Q b').evalState n).ofLp z else 0) =
      if x ⟨anc, hanc_lt⟩ = false ∧ x ⟨0, h0_lt⟩ = bg ⟨0, h0_lt⟩ then
        (C.commitPure b' n).ofLp (x ∘ dualEmbedEmb c r)
      else 0 := by
    by_cases hcond : x ⟨anc, hanc_lt⟩ = false ∧ x ⟨0, h0_lt⟩ = bg ⟨0, h0_lt⟩
    · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
      let z_star : Fin ((C.Q b').wires n) → Bool := x ∘ dualEmbedFin C b' n
      have hglue_eq : glue (dualEmbedFin C b' n) z_star bg = x := by
        funext i
        by_cases hi0 : i = ⟨0, h0_lt⟩
        · subst hi0; rw [hglue_not0]; exact hcond.2.symm
        · by_cases hia : i = ⟨anc, hanc_lt⟩
          · subst hia; rw [hglue_notAnc, hbg_anc]; exact hcond.1.symm
          · have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
            have hia' : i.1 ≠ anc := fun h => hia (Fin.ext h)
            have hi_lt := i.2
            have hmem : ∃ j : Fin ((C.Q b').wires n), dualEmbedFin C b' n j = i := by
              by_cases hir : i.1 < 1 + r
              · refine ⟨⟨c + (i.1 - 1), by have := C.Q_wires b' n; omega⟩, Fin.ext ?_⟩
                simp only [dualEmbedFin, dualEmbedEmb, dualEmbed, Function.Embedding.trans_apply,
                  Function.Embedding.coeFn_mk, finCongr_apply, Fin.val_cast]
                split_ifs <;> omega
              · refine ⟨⟨i.1 - (1 + r), by have := C.Q_wires b' n; omega⟩, Fin.ext ?_⟩
                simp only [dualEmbedFin, dualEmbedEmb, dualEmbed, Function.Embedding.trans_apply,
                  Function.Embedding.coeFn_mk, finCongr_apply, Fin.val_cast]
                split_ifs <;> omega
            obtain ⟨j, rfl⟩ := hmem
            rw [glue_apply_emb]; rfl
      rw [Finset.sum_eq_single z_star
        (fun z _ hz => by
          simp [show x ≠ glue (dualEmbedFin C b' n) z bg from fun hx => hz (by
            dsimp only [z_star]; rw [hx, glue_comp])])
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [hglue_eq, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
        CanonicalBitCommitment.commitPure_apply]
      rfl
    · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [show x ≠ glue (dualEmbedFin C b' n) z bg from fun hx =>
        hcond (by rw [hx, hglue_notAnc, hglue_not0, hbg_anc]; exact ⟨rfl, rfl⟩)]
  have hz1_anc' : z1 ⟨anc, hanc_lt⟩ = false := by
    dsimp only [z1]
    rw [Function.update_of_ne (fun h => h0_ne_anc.symm (congrArg Fin.val h))]
  rw [hsum_eval false z0 rfl, hsum_eval true z1 hz1_anc']
  cases hxa : x ⟨anc, hanc_lt⟩ <;> cases hx0 : x ⟨0, h0_lt⟩ <;> simp [z0, z1, c, r]

private def boolFin1Equiv : Bool ≃ (Fin 1 → Bool) where
  toFun := fun b _ => b
  invFun := fun g => g 0
  left_inv := fun _ => rfl
  right_inv := fun g => funext fun i => by fin_cases i; rfl

private lemma sum_split_left1 {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : (Fin (1 + m) → Bool) → α) :
    (∑ x : Fin (1 + m) → Bool, f x) =
      ∑ b : Bool, ∑ r : Fin m → Bool, f ((splitBitsEquiv 1 m).symm (fun _ => b, r)) := by
  rw [← (splitBitsEquiv 1 m).symm.sum_comp, Fintype.sum_prod_type, ← boolFin1Equiv.sum_comp]
  rfl

private lemma sum_split_right1 {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : (Fin (m + 1) → Bool) → α) :
    (∑ x : Fin (m + 1) → Bool, f x) =
      ∑ c : Fin m → Bool, ∑ a : Bool, f ((splitBitsEquiv m 1).symm (c, fun _ => a)) := by
  rw [← (splitBitsEquiv m 1).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← boolFin1Equiv.sum_comp]; rfl

private lemma dualCommit_commitPure_split (C : CanonicalBitCommitment) (b' : Bool) (n : ℕ)
    (bit : Bool) (rBits : Fin (C.rWires n) → Bool) (cBits : Fin (C.cWires n) → Bool)
    (aBit : Fin 1 → Bool) :
    ((dualCommit C).commitPure b' n).ofLp
        ((splitBitsEquiv (1 + C.rWires n) (C.cWires n + 1)).symm
          ((splitBitsEquiv 1 (C.rWires n)).symm (fun _ => bit, rBits),
            (splitBitsEquiv (C.cWires n) 1).symm (cBits, aBit))) =
      if aBit 0 = true then 0
      else if bit = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (C.commitPure false n).ofLp
            ((splitBitsEquiv (C.cWires n) (C.rWires n)).symm (cBits, rBits))
      else
        (if b' then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (C.commitPure true n).ofLp
            ((splitBitsEquiv (C.cWires n) (C.rWires n)).symm (cBits, rBits)) := by
  rw [dualCommit_commitPure_apply]
  let lhs := (splitBitsEquiv (1 + C.rWires n) (C.cWires n + 1)).symm
    ((splitBitsEquiv 1 (C.rWires n)).symm (fun _ => bit, rBits),
      (splitBitsEquiv (C.cWires n) 1).symm (cBits, aBit))
  have hanc_eq : lhs ⟨1 + C.rWires n + C.cWires n, by omega⟩ = aBit 0 := by
    dsimp only [lhs]
    rw [show (⟨1 + C.rWires n + C.cWires n, by omega⟩ : Fin ((1 + C.rWires n) + (C.cWires n + 1))) =
        Fin.natAdd (1 + C.rWires n) ⟨C.cWires n, by omega⟩ from Fin.ext (by simp),
      splitBitsEquiv_symm_natAdd,
      show (⟨C.cWires n, by omega⟩ : Fin (C.cWires n + 1)) = Fin.natAdd (C.cWires n) ⟨0, by omega⟩
        from Fin.ext (by simp), splitBitsEquiv_symm_natAdd]; rfl
  have h0_eq : lhs ⟨0, by omega⟩ = bit := by
    dsimp only [lhs]
    rw [show (⟨0, by omega⟩ : Fin ((1 + C.rWires n) + (C.cWires n + 1))) =
        Fin.castAdd (C.cWires n + 1) ⟨0, by omega⟩ from Fin.ext (by simp),
      splitBitsEquiv_symm_castAdd,
      show (⟨0, by omega⟩ : Fin (1 + C.rWires n)) = Fin.castAdd (C.rWires n) ⟨0, by omega⟩ from
        Fin.ext (by simp), splitBitsEquiv_symm_castAdd]
  have hcomp_eq : lhs ∘ dualEmbedEmb (C.cWires n) (C.rWires n) =
      (splitBitsEquiv (C.cWires n) (C.rWires n)).symm (cBits, rBits) := by
    funext i
    simp only [Function.comp_apply, dualEmbedEmb, Function.Embedding.coeFn_mk, dualEmbed]
    by_cases hic : i.1 < C.cWires n
    · simp only [hic, ↓reduceIte, lhs]
      rw [show (⟨1 + C.rWires n + i.1, by omega⟩ : Fin ((1 + C.rWires n) + (C.cWires n + 1))) =
          Fin.natAdd (1 + C.rWires n) ⟨i.1, by omega⟩ from Fin.ext (by simp),
        splitBitsEquiv_symm_natAdd,
        show (⟨i.1, by omega⟩ : Fin (C.cWires n + 1)) = Fin.castAdd 1 ⟨i.1, hic⟩ from
          Fin.ext (by simp), splitBitsEquiv_symm_castAdd]
      conv_rhs =>
        rw [show i = Fin.castAdd (C.rWires n) ⟨i.1, hic⟩ from Fin.ext (by simp),
          splitBitsEquiv_symm_castAdd]
    · simp only [hic, ↓reduceIte, lhs]
      rw [show (⟨1 + (i.1 - C.cWires n), by omega⟩ : Fin ((1 + C.rWires n) + (C.cWires n + 1))) =
          Fin.castAdd (C.cWires n + 1) ⟨1 + (i.1 - C.cWires n), by omega⟩ from Fin.ext (by simp),
        splitBitsEquiv_symm_castAdd,
        show (⟨1 + (i.1 - C.cWires n), by omega⟩ : Fin (1 + C.rWires n)) =
          Fin.natAdd 1 ⟨i.1 - C.cWires n, by omega⟩ from Fin.ext (by simp),
        splitBitsEquiv_symm_natAdd]
      conv_rhs =>
        rw [show i = Fin.natAdd (C.cWires n) ⟨i.1 - C.cWires n, by omega⟩ from
          Fin.ext (by dsimp; omega), splitBitsEquiv_symm_natAdd]
  simp only [lhs, hanc_eq, h0_eq, hcomp_eq]

/-- Dual Schatten bound: for Hermitian `H` and any matrix `W` with `|⟨e | W e⟩| ≤ 1` on unit
vectors, `‖(H * W).trace‖ ≤ H.traceNorm`. -/
private lemma norm_trace_mul_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H W : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hW : ∀ v : EuclideanSpace ℂ ι, ‖v‖ = 1 →
      ‖inner ℂ v (WithLp.toLp 2 (W *ᵥ v.ofLp))‖ ≤ 1) :
    ‖(H * W).trace‖ ≤ H.traceNorm := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have htr : (H * W).trace =
      ∑ i : ι, (hH.eigenvalues i : ℂ) * (Uᴴ * W * U) i i := by
    have hcyc : (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ * W).trace =
        (diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * W * U)).trace := by
      calc (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ * W).trace
          = (U * (diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ * W)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ * W * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = (diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * W * U)).trace := by
            simp only [Matrix.mul_assoc]
    conv_lhs => rw [hspec]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [htr, hH.traceNorm_eq_sum_abs_eigenvalues]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hdiag : (Uᴴ * W * U) i i =
      inner ℂ (hH.eigenvectorBasis i)
        (WithLp.toLp 2 (W *ᵥ (hH.eigenvectorBasis i).ofLp)) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, ← Complex.star_def, Matrix.mul_apply, conjTranspose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hUcol (k : ι) : U k i = (hH.eigenvectorBasis i).ofLp k := by
      simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hUcol a, hUcol b]
    ring
  rw [hdiag]
  have hunit : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hle1 := hW (hH.eigenvectorBasis i) hunit
  calc |hH.eigenvalues i| * ‖inner ℂ (hH.eigenvectorBasis i)
          (WithLp.toLp 2 (W *ᵥ (hH.eigenvectorBasis i).ofLp))‖
      ≤ |hH.eigenvalues i| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
    _ = |hH.eigenvalues i| := mul_one _

/-- Statistical binding bound for `dualCommit C`: for any auxiliary register `Z` and unitary
`U_{R', Z}`, `bindingNorm ≤ traceDistance ρ₀ ρ₁`. -/
private lemma dualCommit_bindingNorm_le_traceDistance (C : CanonicalBitCommitment) (n zWires : ℕ)
    (U : unitaryGroup (Fin ((C.cWires n + 1) + zWires) → Bool) ℂ) :
    bindingNorm ((dualCommit C).commitPure false n) ((dualCommit C).commitPure true n) U.1 ≤
      traceDistance (C.commitState false n) (C.commitState true n) := by
  let c := C.cWires n
  let r := C.rWires n
  rw [bindingNorm_eq]
  let M := Matrix.toEuclideanCLM (𝕜 := ℂ)
    (bindingMatrix ((dualCommit C).commitPure false n) ((dualCommit C).commitPure true n) U.1)
  refine ContinuousLinearMap.opNorm_le_bound M (traceDistance_nonneg _ _) fun u => ?_
  by_cases hu : u = 0
  · subst hu; simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let u' : Qubits zWires := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
      inv_mul_cancel₀ hu_pos.ne']
  by_cases hMu : M u' = 0
  · have h0 : M u = 0 := by
      have : u = ((‖u‖ : ℝ) : ℂ) • u' := by
        simp only [u', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hu_pos.ne',
          Complex.ofReal_one, one_smul]
      rw [this, map_smul, hMu, smul_zero]
    rw [h0, norm_zero]
    exact mul_nonneg (traceDistance_nonneg _ _) (norm_nonneg u)
  have hMu_pos : 0 < ‖M u'‖ := norm_pos_iff.mpr hMu
  let v' : Qubits zWires := ((‖M u'‖⁻¹ : ℝ) : ℂ) • M u'
  have hv'_norm : ‖v'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMu_pos),
      inv_mul_cancel₀ hMu_pos.ne']
  have hinner_norm : ‖inner ℂ v' (M u')‖ = ‖M u'‖ := by
    have hself : inner ℂ (M u') (M u') = ((‖M u'‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [v', inner_smul_left, Complex.conj_ofReal, hself, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    field_simp [hMu_pos.ne']
  -- Define contraction `W` on `Fin c → Bool`
  let W : Matrix (Fin c → Bool) (Fin c → Bool) ℂ :=
    Matrix.of fun c₁ c₂ =>
      ∑ z' : Fin zWires → Bool, ∑ z : Fin zWires → Bool,
        star (v'.ofLp z') *
          U.1 ((splitBitsEquiv (c + 1) zWires).symm
              ((splitBitsEquiv c 1).symm (c₁, fun _ => false), z'))
            ((splitBitsEquiv (c + 1) zWires).symm
              ((splitBitsEquiv c 1).symm (c₂, fun _ => false), z)) *
          u'.ofLp z
  -- Relate `inner ℂ v' (M u')` to `(1/2) * Tr((ρ₀ - ρ₁) * W)`
  have hinner_eq : inner ℂ v' (M u') =
      (1 / 2 : ℂ) * ((C.commitState false n - C.commitState true n) * W).trace := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, ← Complex.star_def, M, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, bindingMatrix_apply, Finset.sum_mul]
    have hinv2 : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    let uE (z' z : Fin zWires → Bool) (c₁ c₂ : Fin c → Bool) : ℂ :=
      U.1 ((splitBitsEquiv (c + 1) zWires).symm
            ((splitBitsEquiv c 1).symm (c₁, fun _ => false), z'))
        ((splitBitsEquiv (c + 1) zWires).symm ((splitBitsEquiv c 1).symm (c₂, fun _ => false), z))
    have hinner_zz (z' z : Fin zWires → Bool) :
        (∑ br : Fin (1 + r) → Bool, ∑ ca₁ : Fin (c + 1) → Bool, ∑ ca₂ : Fin (c + 1) → Bool,
          star (((dualCommit C).commitPure true n).ofLp
              ((splitBitsEquiv (1 + r) (c + 1)).symm (br, ca₁))) *
            U.1 ((splitBitsEquiv (c + 1) zWires).symm (ca₁, z'))
              ((splitBitsEquiv (c + 1) zWires).symm (ca₂, z)) *
            ((dualCommit C).commitPure false n).ofLp
              ((splitBitsEquiv (1 + r) (c + 1)).symm (br, ca₂)) *
            u'.ofLp z * star (v'.ofLp z')) =
        (1 / 2 : ℂ) * ∑ c₂ : Fin c → Bool, ∑ c₁ : Fin c → Bool,
          (C.commitState false n - C.commitState true n) c₂ c₁ *
            (star (v'.ofLp z') * uE z' z c₁ c₂ * u'.ofLp z) := by
      rw [sum_split_left1]
      dsimp only [c, r]
      simp_rw [sum_split_right1, dualCommit_commitPure_split, Fintype.sum_bool]
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_zero, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, one_mul, neg_mul, star_mul', star_neg]
      let term (b' : Bool) (rBits : Fin r → Bool) (c₁ c₂ : Fin c → Bool) : ℂ :=
        star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          star ((C.commitPure b' n).ofLp ((splitBitsEquiv c r).symm (c₁, rBits))) * uE z' z c₁ c₂ *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (C.commitPure b' n).ofLp ((splitBitsEquiv c r).symm (c₂, rBits))) *
          u'.ofLp z * star (v'.ofLp z')
      have hswap1 (b' : Bool) :
          (∑ rBits, ∑ c₁, ∑ c₂, term b' rBits c₁ c₂) =
          (1 / 2 : ℂ) * ∑ c₂, ∑ c₁,
            (C.commitState b' n) c₂ c₁ * (star (v'.ofLp z') * uE z' z c₁ c₂ * u'.ofLp z) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, CanonicalBitCommitment.commitState_eq, partialTraceSuffix_apply,
          pureState_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun rBits _ => ?_
        calc term b' rBits c₁ c₂
            = (star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                ((C.commitPure b' n).ofLp ((splitBitsEquiv c r).symm (c₂, rBits)) *
                  star ((C.commitPure b' n).ofLp ((splitBitsEquiv c r).symm (c₁, rBits))) *
                  (star (v'.ofLp z') * uE z' z c₁ c₂ * u'.ofLp z)) := by dsimp only [term]; ring
          _ = _ := by rw [hinv2]
      have hneg_pull : (∑ rBits, ∑ c₁, ∑ c₂, -term true rBits c₁ c₂) =
          -(∑ rBits, ∑ c₁, ∑ c₂, term true rBits c₁ c₂) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_neg_distrib]
      have hrewrite :
          (∑ rBits, ∑ c₁, ∑ c₂, -term true rBits c₁ c₂) +
            (∑ rBits, ∑ c₁, ∑ c₂, term false rBits c₁ c₂) =
          (1 / 2 : ℂ) * ∑ c₂, ∑ c₁,
            (C.commitState false n - C.commitState true n) c₂ c₁ *
              (star (v'.ofLp z') * uE z' z c₁ c₂ * u'.ofLp z) := by
        rw [hneg_pull, hswap1 false, hswap1 true, ← mul_neg, ← mul_add, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c₁ _ => by simp only [Matrix.sub_apply]; ring
      exact hrewrite
    calc _ = ∑ z' : Fin zWires → Bool, ∑ z : Fin zWires → Bool,
            (1 / 2 : ℂ) * ∑ c₂ : Fin c → Bool, ∑ c₁ : Fin c → Bool,
              (C.commitState false n - C.commitState true n) c₂ c₁ *
                (star (v'.ofLp z') * uE z' z c₁ c₂ * u'.ofLp z) :=
          Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z _ => hinner_zz z' z
      _ = (1 / 2 : ℂ) * ((C.commitState false n - C.commitState true n) * W).trace := by
          simp_rw [← Finset.mul_sum]
          congr 1
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, W, Matrix.of_apply,
            Finset.mul_sum]
          let e : ((Fin zWires → Bool) × (Fin zWires → Bool) × (Fin c → Bool) × (Fin c → Bool)) ≃
              ((Fin c → Bool) × (Fin c → Bool) × (Fin zWires → Bool) × (Fin zWires → Bool)) :=
            { toFun := fun ⟨z', z, c₂, c₁⟩ => ⟨c₂, c₁, z', z⟩
              invFun := fun ⟨c₂, c₁, z', z⟩ => ⟨z', z, c₂, c₁⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have h := e.sum_comp fun p =>
            (C.commitState false n - C.commitState true n) p.1 p.2.1 *
              (star (v'.ofLp p.2.2.1) * uE p.2.2.1 p.2.2.2 p.2.1 p.1 * u'.ofLp p.2.2.2)
          simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, uE] at h
          exact h
  -- Bound `‖inner ℂ e (W *ᵥ e)‖ ≤ 1` for unit vectors `e : EuclideanSpace ℂ (Fin c → Bool)`
  have hW_contr : ∀ e : EuclideanSpace ℂ (Fin c → Bool), ‖e‖ = 1 →
      ‖inner ℂ e (WithLp.toLp 2 (W *ᵥ e.ofLp))‖ ≤ 1 := by
    intro e he
    let emb (x : EuclideanSpace ℂ (Fin c → Bool)) (w : Qubits zWires) : Qubits ((c + 1) + zWires) :=
      WithLp.toLp 2 fun q =>
        let p := splitBitsEquiv (c + 1) zWires q
        let ca := splitBitsEquiv c 1 p.1
        if ca.2 0 = false then x.ofLp ca.1 * w.ofLp p.2 else 0
    have hemb_norm (x : EuclideanSpace ℂ (Fin c → Bool)) (w : Qubits zWires)
        (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) : ‖emb x w‖ = 1 := by
      have hsq : ‖emb x w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← (splitBitsEquiv (c + 1) zWires).symm.sum_comp]
        simp only [Fintype.sum_prod_type, emb, Equiv.apply_symm_apply]
        rw [sum_split_right1]
        simp only [Equiv.apply_symm_apply, Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          zero_add, norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq,
          hx, hw, one_pow, mul_one]
      nlinarith [norm_nonneg (emb x w)]
    have hinner_W : inner ℂ e (WithLp.toLp 2 (W *ᵥ e.ofLp)) =
        inner ℂ (emb e v') (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (emb e u')) := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, ← Complex.star_def, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
        dotProduct, W, Matrix.of_apply, Finset.sum_mul]
      rw [← (splitBitsEquiv (c + 1) zWires).symm.sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [sum_split_right1]
      simp only [emb, Equiv.apply_symm_apply, Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte,
        star_zero, mul_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      dsimp only [c]
      have hrhs (z' : Fin zWires → Bool) :
          (∑ q : Fin ((C.cWires n + 1) + zWires) → Bool,
            U.1 ((splitBitsEquiv (C.cWires n + 1) zWires).symm
                ((splitBitsEquiv (C.cWires n) 1).symm (c₁, fun _ => false), z')) q *
              (if (splitBitsEquiv (C.cWires n) 1 (splitBitsEquiv (C.cWires n + 1) zWires q).1).2 0 =
                  false then
                e.ofLp (splitBitsEquiv (C.cWires n) 1
                    (splitBitsEquiv (C.cWires n + 1) zWires q).1).1 *
                  u'.ofLp (splitBitsEquiv (C.cWires n + 1) zWires q).2
              else 0)) =
          ∑ c₂ : Fin (C.cWires n) → Bool, ∑ z : Fin zWires → Bool,
            U.1 ((splitBitsEquiv (C.cWires n + 1) zWires).symm
                ((splitBitsEquiv (C.cWires n) 1).symm (c₁, fun _ => false), z'))
              ((splitBitsEquiv (C.cWires n + 1) zWires).symm
                ((splitBitsEquiv (C.cWires n) 1).symm (c₂, fun _ => false), z)) *
              (e.ofLp c₂ * u'.ofLp z) := by
        rw [← (splitBitsEquiv (C.cWires n + 1) zWires).symm.sum_comp, Fintype.sum_prod_type,
          sum_split_right1]
        simp only [Equiv.apply_symm_apply, Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte,
          mul_zero, Finset.sum_const_zero, zero_add]
      have hrhs_all :
          (∑ z' : Fin zWires → Bool, ∑ q : Fin ((C.cWires n + 1) + zWires) → Bool,
            U.1 ((splitBitsEquiv (C.cWires n + 1) zWires).symm
                ((splitBitsEquiv (C.cWires n) 1).symm (c₁, fun _ => false), z')) q *
              (if (splitBitsEquiv (C.cWires n) 1
                  (splitBitsEquiv (C.cWires n + 1) zWires q).1).2 0 = false then
                e.ofLp (splitBitsEquiv (C.cWires n) 1
                    (splitBitsEquiv (C.cWires n + 1) zWires q).1).1 *
                  u'.ofLp (splitBitsEquiv (C.cWires n + 1) zWires q).2
              else 0) * star (e.ofLp c₁ * v'.ofLp z')) =
          ∑ z' : Fin zWires → Bool, ∑ c₂ : Fin (C.cWires n) → Bool, ∑ z : Fin zWires → Bool,
            U.1 ((splitBitsEquiv (C.cWires n + 1) zWires).symm
                ((splitBitsEquiv (C.cWires n) 1).symm (c₁, fun _ => false), z'))
              ((splitBitsEquiv (C.cWires n + 1) zWires).symm
                ((splitBitsEquiv (C.cWires n) 1).symm (c₂, fun _ => false), z)) *
              (e.ofLp c₂ * u'.ofLp z) * (star (v'.ofLp z') * star (e.ofLp c₁)) := by
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [← Finset.sum_mul, hrhs z', Finset.sum_mul, star_mul']
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hrhs_all, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ => ?_
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hinner_W]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (emb e v')
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (emb e u'))
    have hUnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (emb e u')‖ = ‖emb e u'‖ := by
      have hUstar : U.1ᴴ * U.1 = 1 := by
        simpa only [Submonoid.coe_mul, Submonoid.coe_one, Unitary.coe_star,
          Matrix.star_eq_conjTranspose] using congrArg Subtype.val (Unitary.star_mul_self U)
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (emb e u')‖ ^ 2 = ‖emb e u'‖ ^ 2 := by
        have h1 : (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (emb e u'))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (emb e u'))).re =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (emb e u')‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have h2 : (inner ℂ (emb e u') (emb e u')).re = ‖emb e u'‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [← h1, ← h2]
        congr 1
        rw [PiLp.inner_apply, PiLp.inner_apply]
        simp only [RCLike.inner_apply, ← Complex.star_def, Matrix.ofLp_toEuclideanCLM,
          Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        calc _ = ∑ b, ∑ d, ((U.1ᴴ * U.1) b d) * ((emb e u').ofLp d * star ((emb e u').ofLp b)) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
              simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ d, (emb e u').ofLp d * star ((emb e u').ofLp d) := by
              rw [hUstar, Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb])
                (fun habs => (habs (Finset.mem_univ _)).elim)]
              simp
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (emb e u')),
        norm_nonneg (emb e u')]
    rw [hUnorm, hemb_norm e v' he hv'_norm, hemb_norm e u' he hu'_norm, mul_one] at hcs
    exact hcs
  -- Conclude `‖M u'‖ ≤ traceDistance` and scale by `‖u‖`
  have hΔH : (C.commitState false n - C.commitState true n).IsHermitian :=
    (C.isDensityMatrix_commitState false n).posSemidef.isHermitian.sub
      (C.isDensityMatrix_commitState true n).posSemidef.isHermitian
  have hMu'_le : ‖M u'‖ ≤ traceDistance (C.commitState false n) (C.commitState true n) := by
    rw [← hinner_norm, hinner_eq, norm_mul, traceDistance]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_trace_mul_le_traceNorm hΔH hW_contr) (by norm_num)
  have hMu_eq : ‖M u‖ = ‖u‖ * ‖M u'‖ := by
    have : u = ((‖u‖ : ℝ) : ℂ) • u' := by
      simp only [u', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hu_pos.ne',
        Complex.ofReal_one, one_smul]
    conv_lhs =>
      rw [this, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
  rw [hMu_eq]
  nlinarith [norm_nonneg u]

/-- Wire permutation swapping wire `0` (commitment bit `B`) past `R` (`[1, 1 + r)`) so that
`[0, r)` holds `R` and `[r, r + (1 + a))` holds `(B, aux)`. -/
private def swapB (r i : ℕ) : ℕ :=
  if i = 0 then r else if i ≤ r then i - 1 else i

private def swapBEquiv (r a : ℕ) : Fin ((1 + r) + a) ≃ Fin (r + (1 + a)) where
  toFun i := ⟨swapB r i.1, by have := i.2; dsimp only [swapB]; split_ifs <;> omega⟩
  invFun j := ⟨if j.1 < r then j.1 + 1 else if j.1 = r then 0 else j.1, by
    have := j.2; split_ifs <;> omega⟩
  left_inv i := by ext; have := i.2; dsimp only [swapB]; split_ifs <;> omega
  right_inv j := by
    ext; have hj := j.2; dsimp only
    by_cases h1 : j.1 < r
    · simp [swapB, h1, show j.1 + 1 ≤ r by omega]
    · by_cases h2 : j.1 = r
      · simp [swapB, h2]
      · simp [swapB, h1, h2, show j.1 ≠ 0 by omega, show ¬(j.1 ≤ r) by omega]

private lemma unitary_mapWires_equiv {M N : ℕ} (e : Fin M ≃ Fin N) (f : ℕ → ℕ)
    (hf : ∀ i : Fin M, f i.1 = (e i).1) {gs : List QGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed M) (y₁ y₂ : Fin N → Bool) :
    (QGateCode.unitary N (gs.map (QGateCode.mapWires f)) : Matrix _ _ ℂ) y₁ y₂ =
      (QGateCode.unitary M gs : Matrix _ _ ℂ) (y₁ ∘ e) (y₂ ∘ e) := by
  have heval := QGateCode.eval_mapWires_ket e.toEmbedding f hf hgs y₂
  rw [QGateCode.unitary_apply, heval, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hglue_eq (z : Fin M → Bool) : glue e.toEmbedding z y₂ = z ∘ e.symm := by
    funext j
    conv_lhs => rw [(e.apply_symm_apply j).symm]
    exact glue_apply_emb e.toEmbedding z y₂ (e.symm j)
  rw [Finset.sum_eq_single (y₁ ∘ e)
    (fun z _ hz => by
      simp [show y₁ ≠ glue e.toEmbedding z y₂ from fun hy => hz (by
        rw [hglue_eq] at hy; funext i; simpa using (congrFun hy (e i)).symm)])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  have hmatch : y₁ = glue e.toEmbedding (y₁ ∘ e) y₂ := by rw [hglue_eq]; funext j; simp
  rw [ite_eq_left_iff.mpr (fun h => (h hmatch).elim), QGateCode.unitary_apply]
  rfl

/-- Computational hiding of `dualCommit C` from computational binding of `C`: every distinguisher
`A` on `(B, R)` yields a binding adversary `B` on `R` with `|Adv_A| ≤ bindingNorm_B`. -/
private lemma dualCommit_isCompHiding (C : CanonicalBitCommitment) (hBind : C.IsCompBinding) :
    (dualCommit C).IsCompHiding := by
  intro A
  let B : NonUniformQPTBindingAdversary C.rWires :=
    { zWires := fun n => 1 + (A.adviceWires n + A.ancWires n)
      gates := fun n =>
        let mapped := (A.gates n).map (QGateCode.mapWires (swapB (C.rWires n)))
        mapped ++ pauliZGate (C.rWires n) ++ QGateCode.reverseInv mapped
      zWires_poly :=
        (PolynomiallyBounded.const 1).add (A.adviceWires_poly.add A.ancWires_poly)
      gates_poly := by
        have hlen : ∀ n,
            ((A.gates n).map (QGateCode.mapWires (swapB (C.rWires n))) ++
              pauliZGate (C.rWires n) ++
              QGateCode.reverseInv
                ((A.gates n).map (QGateCode.mapWires (swapB (C.rWires n))))).length =
            2 * (A.gates n).length + 3 := fun n => by
          simp only [List.length_append, List.length_map, QGateCode.length_reverseInv,
            length_pauliZGate]
          omega
        simp_rw [hlen]
        exact ((PolynomiallyBounded.const 2).mul A.gates_poly).add (PolynomiallyBounded.const 3)
      wellFormed := fun n g hg => by
        set r := C.rWires n
        set a := A.adviceWires n + A.ancWires n
        have hmap_wf : ∀ g' ∈ (A.gates n).map (QGateCode.mapWires (swapB r)),
            g'.WellFormed (r + (1 + a)) := by
          intro g' hg'
          obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg'
          have hwf0 : g0.WellFormed ((1 + r) + a) := A.wellFormed n g0 hg0
          exact QGateCode.wellFormed_mapWires
            (fun i hi => by dsimp only [swapB]; split_ifs <;> omega)
            (fun i hi j hj heq => by dsimp only [swapB] at heq; split_ifs at heq <;> omega) hwf0
        simp only [List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · exact hmap_wf g hg
        · exact wellFormed_pauliZGate (by omega) g hg
        · exact QGateCode.wellFormed_reverseInv hmap_wf g hg }
  obtain ⟨δ, hδ, hδ_ev⟩ := hBind B
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hδ_ev] with n hn
  let c := C.cWires n
  let r := C.rWires n
  let a := A.adviceWires n + A.ancWires n
  let zW := 1 + a
  -- Unit vectors `u = |0⟩ ⊗ auxState` and `v = |1⟩ ⊗ auxState` on `Z`
  let mkZ (bit : Bool) : Qubits zW :=
    WithLp.toLp 2 fun q =>
      if q ⟨0, by omega⟩ = bit then
        (A.auxState n).ofLp (splitBitsEquiv 1 a q).2
      else 0
  have hnorm_mkZ (bit : Bool) : ‖mkZ bit‖ = 1 := by
    have hsq : ‖mkZ bit‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, sum_split_left1]
      have h0_apply (b0 : Bool) (aux : Fin a → Bool) :
          (splitBitsEquiv 1 a).symm (fun _ => b0, aux) ⟨0, by omega⟩ = b0 :=
        splitBitsEquiv_symm_castAdd 1 a (fun _ => b0) aux ⟨0, by omega⟩
      simp only [mkZ, Equiv.apply_symm_apply, h0_apply, Fintype.sum_bool]
      cases bit <;>
        simp [← EuclideanSpace.norm_sq_eq, A.norm_auxState n]
    nlinarith [norm_nonneg (mkZ bit)]
  -- Shorthand for distinguisher unitary `W_A`
  let WA : Matrix (Fin ((1 + r) + a) → Bool) (Fin ((1 + r) + a) → Bool) ℂ :=
    (QGateCode.unitary (A.totalWires n) (A.gates n)).1
  have hWA_star : WAᴴ * WA = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self (QGateCode.unitary (A.totalWires n) (A.gates n)))
  -- Compute matrix entries of `B.unitary n` in terms of `WA`
  let mapped := (A.gates n).map (QGateCode.mapWires (swapB r))
  have hmap_wf : ∀ g ∈ mapped, g.WellFormed (r + zW) := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have hwf0 : g0.WellFormed ((1 + r) + a) := A.wellFormed n g0 hg0
    exact QGateCode.wellFormed_mapWires
      (fun i hi => by dsimp only [swapB]; split_ifs <;> omega)
      (fun i hi j hj heq => by dsimp only [swapB] at heq; split_ifs at heq <;> omega) hwf0
  have hBU_entry (y₁ y₂ : Fin (r + zW) → Bool) :
      (B.unitary n).1 y₁ y₂ =
        ∑ w : Fin ((1 + r) + a) → Bool,
          star (WA w (y₁ ∘ swapBEquiv r a)) *
            (if w ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
            WA w (y₂ ∘ swapBEquiv r a) := by
    have hsplit : B.gates n = mapped ++ pauliZGate r ++ QGateCode.reverseInv mapped := rfl
    have hmul : (B.unitary n).1 =
        (QGateCode.unitary (r + zW) (QGateCode.reverseInv mapped)).1 *
          (QGateCode.unitary (r + zW) (pauliZGate r)).1 *
          (QGateCode.unitary (r + zW) mapped).1 := by
      simp only [NonUniformQPTBindingAdversary.unitary_eq, hsplit, QGateCode.unitary_append,
        Submonoid.coe_mul, Matrix.mul_assoc]
      rfl
    have hinv : (QGateCode.unitary (r + zW) (QGateCode.reverseInv mapped)).1 =
        ((QGateCode.unitary (r + zW) mapped).1)ᴴ := by
      have h1 : (QGateCode.unitary (r + zW) (QGateCode.reverseInv mapped)).1 *
          (QGateCode.unitary (r + zW) mapped).1 = 1 := by
        simpa only [Submonoid.coe_mul, Submonoid.coe_one] using
          congrArg Subtype.val (QGateCode.unitary_reverseInv_mul hmap_wf)
      have h2 : (QGateCode.unitary (r + zW) mapped).1 *
          ((QGateCode.unitary (r + zW) mapped).1)ᴴ = 1 := by
        simpa only [Submonoid.coe_mul, Submonoid.coe_one, Unitary.coe_star,
          Matrix.star_eq_conjTranspose] using
          congrArg Subtype.val (Unitary.mul_star_self (QGateCode.unitary (r + zW) mapped))
      calc (QGateCode.unitary (r + zW) (QGateCode.reverseInv mapped)).1
          = (QGateCode.unitary (r + zW) (QGateCode.reverseInv mapped)).1 *
              ((QGateCode.unitary (r + zW) mapped).1 *
                ((QGateCode.unitary (r + zW) mapped).1)ᴴ) := by rw [h2, Matrix.mul_one]
        _ = ((QGateCode.unitary (r + zW) (QGateCode.reverseInv mapped)).1 *
              (QGateCode.unitary (r + zW) mapped).1) *
              ((QGateCode.unitary (r + zW) mapped).1)ᴴ := by rw [Matrix.mul_assoc]
        _ = ((QGateCode.unitary (r + zW) mapped).1)ᴴ := by rw [h1, Matrix.one_mul]
    have hZ (q₁ q₂ : Fin (r + zW) → Bool) :
        (QGateCode.unitary (r + zW) (pauliZGate r)).1 q₁ q₂ =
          if q₁ = q₂ then (if q₂ ⟨r, by omega⟩ then (-1 : ℂ) else 1) else 0 := by
      rw [QGateCode.unitary_apply, eval_pauliZGate_ket (by omega) q₂]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one,
        mul_zero]
    rw [hmul, hinv]
    simp only [Matrix.mul_apply, conjTranspose_apply, hZ, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    let he_bij : (Fin ((1 + r) + a) → Bool) ≃ (Fin (r + zW) → Bool) :=
      Equiv.arrowCongr (swapBEquiv r a) (Equiv.refl Bool)
    rw [← he_bij.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw_comp : (he_bij w) ∘ swapBEquiv r a = w := by funext i; simp [he_bij]
    have hwr : he_bij w ⟨r, by omega⟩ = w ⟨0, by omega⟩ := by
      simp only [he_bij, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
      congr 1; apply Fin.ext; simp [swapBEquiv]
    rw [unitary_mapWires_equiv (swapBEquiv r a) (swapB r) (fun _ => rfl) (A.wellFormed n),
      unitary_mapWires_equiv (swapBEquiv r a) (swapB r) (fun _ => rfl) (A.wellFormed n),
      hw_comp, hwr]
  -- Define amplitude vectors `amp false c w` and `amp true c w`
  let amp (b' : Bool) (cBits : Fin c → Bool) (w : Fin ((1 + r) + a) → Bool) : ℂ :=
    ∑ rBits : Fin r → Bool, ∑ aux : Fin a → Bool,
      WA w ((splitBitsEquiv (1 + r) a).symm
          ((splitBitsEquiv 1 r).symm (fun _ => b', rBits), aux)) *
        (C.commitPure b' n).ofLp ((splitBitsEquiv c r).symm (cBits, rBits)) *
        (A.auxState n).ofLp aux
  -- Helper: wire-swap composition on split `(rBits, (b', aux))`
  have hswap_bits (b' : Bool) (rBits : Fin r → Bool) (aux : Fin a → Bool) :
      ((splitBitsEquiv r zW).symm (rBits, (splitBitsEquiv 1 a).symm (fun _ => b', aux))) ∘
        swapBEquiv r a =
      (splitBitsEquiv (1 + r) a).symm ((splitBitsEquiv 1 r).symm (fun _ => b', rBits), aux) := by
    funext i
    simp only [Function.comp_apply, swapBEquiv, Equiv.coe_fn_mk, swapB]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]
      rw [show (⟨r, by omega⟩ : Fin (r + zW)) = Fin.natAdd r ⟨0, by omega⟩ from Fin.ext (by simp),
        splitBitsEquiv_symm_natAdd,
        show (⟨0, by omega⟩ : Fin (1 + a)) = Fin.castAdd a ⟨0, by omega⟩ from Fin.ext (by simp),
        splitBitsEquiv_symm_castAdd]
      conv_rhs =>
        rw [show i = Fin.castAdd a ⟨0, by omega⟩ from Fin.ext (by simp [hi0]),
          splitBitsEquiv_symm_castAdd,
          show (⟨0, by omega⟩ : Fin (1 + r)) = Fin.castAdd r ⟨0, by omega⟩ from Fin.ext (by simp),
          splitBitsEquiv_symm_castAdd]
    · simp only [hi0, ↓reduceIte]
      by_cases hir : i.1 ≤ r
      · simp only [hir, ↓reduceIte]
        rw [show (⟨i.1 - 1, by omega⟩ : Fin (r + zW)) = Fin.castAdd zW ⟨i.1 - 1, by omega⟩ from
          Fin.ext (by simp), splitBitsEquiv_symm_castAdd]
        conv_rhs =>
          rw [show i = Fin.castAdd a ⟨i.1, by omega⟩ from Fin.ext (by simp),
            splitBitsEquiv_symm_castAdd,
            show (⟨i.1, by omega⟩ : Fin (1 + r)) = Fin.natAdd 1 ⟨i.1 - 1, by omega⟩ from
              Fin.ext (by dsimp; omega), splitBitsEquiv_symm_natAdd]
      · simp only [hir, ↓reduceIte]
        rw [show (⟨i.1, by omega⟩ : Fin (r + zW)) = Fin.natAdd r ⟨i.1 - r, by omega⟩ from
          Fin.ext (by dsimp; omega), splitBitsEquiv_symm_natAdd,
          show (⟨i.1 - r, by omega⟩ : Fin (1 + a)) = Fin.natAdd 1 ⟨i.1 - (1 + r), by omega⟩ from
            Fin.ext (by dsimp; omega), splitBitsEquiv_symm_natAdd]
        conv_rhs =>
          rw [show i = Fin.natAdd (1 + r) ⟨i.1 - (1 + r), by omega⟩ from Fin.ext (by dsimp; omega),
            splitBitsEquiv_symm_natAdd]
  -- 1. Orthogonality: `∑ w, star (amp true cBits w) * amp false cBits w = 0`
  have horth (cBits : Fin c → Bool) :
      ∑ w : Fin ((1 + r) + a) → Bool, star (amp true cBits w) * amp false cBits w = 0 := by
    simp only [amp, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun aux₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r₂ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun aux₂ _ => ?_
    let q₁ := (splitBitsEquiv (1 + r) a).symm ((splitBitsEquiv 1 r).symm (fun _ => true, r₂), aux₂)
    let q₂ := (splitBitsEquiv (1 + r) a).symm ((splitBitsEquiv 1 r).symm (fun _ => false, r₁), aux₁)
    have hqne : q₁ ≠ q₂ := by
      intro h; have h0 := congrFun h ⟨0, by omega⟩
      have h1 : q₁ ⟨0, by omega⟩ = true :=
        (splitBitsEquiv_symm_castAdd (1 + r) a _ aux₂ ⟨0, by omega⟩).trans
          (splitBitsEquiv_symm_castAdd 1 r (fun _ => true) r₂ ⟨0, by omega⟩)
      have h2 : q₂ ⟨0, by omega⟩ = false :=
        (splitBitsEquiv_symm_castAdd (1 + r) a _ aux₁ ⟨0, by omega⟩).trans
          (splitBitsEquiv_symm_castAdd 1 r (fun _ => false) r₁ ⟨0, by omega⟩)
      rw [h1, h2] at h0; exact Bool.noConfusion h0
    have hWA0 : ∑ w : Fin ((1 + r) + a) → Bool, star (WA w q₁) * WA w q₂ = 0 := by
      simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hqne, ↓reduceIte] using
        congrFun (congrFun hWA_star q₁) q₂
    calc _ = (star ((C.commitPure true n).ofLp ((splitBitsEquiv c r).symm (cBits, r₂))) *
            star ((A.auxState n).ofLp aux₂) *
            (C.commitPure false n).ofLp ((splitBitsEquiv c r).symm (cBits, r₁)) *
            (A.auxState n).ofLp aux₁) *
          (∑ w : Fin ((1 + r) + a) → Bool, star (WA w q₁) * WA w q₂) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
      _ = 0 := by rw [hWA0, mul_zero]
  -- 2. Binding inner product = `-2 * ∑ cBits, ∑ w, [w 0 = true] * star (amp true) * amp false`
  have hbind_eq :
      inner ℂ (mkZ true)
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (bindingMatrix (C.commitPure false n) (C.commitPure true n) (B.unitary n).1)
            (mkZ false)) =
        -2 * ∑ cBits : Fin c → Bool, ∑ w : Fin ((1 + r) + a) → Bool,
          if w ⟨0, by omega⟩ = true then star (amp true cBits w) * amp false cBits w else 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, ← Complex.star_def, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, bindingMatrix_apply]
    have hsum_z (b' : Bool) (f : (Fin zW → Bool) → ℂ) :
        (∑ q : Fin zW → Bool, f q * (if b' then star ((mkZ true).ofLp q) else (mkZ false).ofLp q)) =
          ∑ aux : Fin a → Bool,
            f ((splitBitsEquiv 1 a).symm (fun _ => b', aux)) *
              (if b' then star ((A.auxState n).ofLp aux) else (A.auxState n).ofLp aux) := by
      rw [sum_split_left1, Fintype.sum_bool]
      have h0_apply (b0 : Bool) (aux : Fin a → Bool) :
          (splitBitsEquiv 1 a).symm (fun _ => b0, aux) ⟨0, by omega⟩ = b0 :=
        splitBitsEquiv_symm_castAdd 1 a (fun _ => b0) aux ⟨0, by omega⟩
      cases b'
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mkZ, h0_apply,
          Equiv.apply_symm_apply, mul_zero, Finset.sum_const_zero, zero_add]
      · simp only [↓reduceIte, mkZ, h0_apply, Bool.false_eq_true, Equiv.apply_symm_apply,
          star_zero, mul_zero, Finset.sum_const_zero, add_zero]
    have hL1 := hsum_z true fun z' =>
      ∑ z : Fin zW → Bool,
        (∑ cBits : Fin c → Bool, ∑ r₁ : Fin r → Bool, ∑ r₂ : Fin r → Bool,
          star ((C.commitPure true n).ofLp ((splitBitsEquiv c r).symm (cBits, r₁))) *
            (B.unitary n).1 ((splitBitsEquiv r zW).symm (r₁, z'))
              ((splitBitsEquiv r zW).symm (r₂, z)) *
            (C.commitPure false n).ofLp ((splitBitsEquiv c r).symm (cBits, r₂))) *
          (mkZ false).ofLp z
    simp only [↓reduceIte] at hL1
    rw [hL1]
    have hL2 (aux₁ : Fin a → Bool) := hsum_z false fun z =>
      ∑ cBits : Fin c → Bool, ∑ r₁ : Fin r → Bool, ∑ r₂ : Fin r → Bool,
        star ((C.commitPure true n).ofLp ((splitBitsEquiv c r).symm (cBits, r₁))) *
          (B.unitary n).1
            ((splitBitsEquiv r zW).symm (r₁, (splitBitsEquiv 1 a).symm (fun _ => true, aux₁)))
            ((splitBitsEquiv r zW).symm (r₂, z)) *
          (C.commitPure false n).ofLp ((splitBitsEquiv c r).symm (cBits, r₂))
    simp only [Bool.false_eq_true, ↓reduceIte] at hL2
    simp_rw [hL2, hBU_entry, hswap_bits]
    let eW (b' : Bool) (w : Fin ((1 + r) + a) → Bool) (rBits : Fin r → Bool) (aux : Fin a → Bool) :
        ℂ :=
      WA w ((splitBitsEquiv (1 + r) a).symm ((splitBitsEquiv 1 r).symm (fun _ => b', rBits), aux))
    have hcollapse :
        (∑ aux₁ : Fin a → Bool, (∑ aux₂ : Fin a → Bool,
          (∑ cBits : Fin c → Bool, ∑ r₁ : Fin r → Bool, ∑ r₂ : Fin r → Bool,
            star ((C.commitPure true n).ofLp ((splitBitsEquiv c r).symm (cBits, r₁))) *
              (∑ w : Fin ((1 + r) + a) → Bool,
                star (eW true w r₁ aux₁) * (if w ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
                  eW false w r₂ aux₂) *
              (C.commitPure false n).ofLp ((splitBitsEquiv c r).symm (cBits, r₂))) *
            (A.auxState n).ofLp aux₂) * star ((A.auxState n).ofLp aux₁)) =
        ∑ cBits : Fin c → Bool, ∑ w : Fin ((1 + r) + a) → Bool,
          (if w ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
            (star (amp true cBits w) * amp false cBits w) := by
      simp only [amp, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      let e : ((Fin a → Bool) × (Fin a → Bool) × (Fin c → Bool) × (Fin r → Bool) ×
          (Fin r → Bool) × (Fin ((1 + r) + a) → Bool)) ≃
          ((Fin c → Bool) × (Fin ((1 + r) + a) → Bool) × (Fin r → Bool) ×
          (Fin a → Bool) × (Fin r → Bool) × (Fin a → Bool)) :=
        { toFun := fun ⟨a1, a2, cb, r1, r2, w⟩ => ⟨cb, w, r2, a2, r1, a1⟩
          invFun := fun ⟨cb, w, r2, a2, r1, a1⟩ => ⟨a1, a2, cb, r1, r2, w⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hRHS := (e.sum_comp fun p =>
        (if p.2.1 ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
          (star (eW true p.2.1 p.2.2.2.2.1 p.2.2.2.2.2) *
              star ((C.commitPure true n).ofLp ((splitBitsEquiv c r).symm (p.1, p.2.2.2.2.1))) *
            star ((A.auxState n).ofLp p.2.2.2.2.2) *
            (eW false p.2.1 p.2.2.1 p.2.2.2.1 *
              (C.commitPure false n).ofLp ((splitBitsEquiv c r).symm (p.1, p.2.2.1)) *
              (A.auxState n).ofLp p.2.2.2.1))).symm
      simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, eW] at hRHS
      refine (Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun cb _ => Finset.sum_congr rfl fun r1 _ =>
          Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun w _ => by
            dsimp only [eW]; ring).trans (hRHS.symm.trans ?_)
      refine Finset.sum_congr rfl fun cb _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a1 _ => by ring
    rw [hcollapse, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cBits _ => ?_
    have hsplit_ite (w : Fin ((1 + r) + a) → Bool) :
        (if w ⟨0, by omega⟩ then (-1 : ℂ) else 1) * (star (amp true cBits w) * amp false cBits w) =
          star (amp true cBits w) * amp false cBits w +
            (-2) * (if w ⟨0, by omega⟩ = true then
              star (amp true cBits w) * amp false cBits w else 0) := by
      cases w ⟨0, by omega⟩ <;> simp; ring
    simp_rw [hsplit_ite]
    rw [Finset.sum_add_distrib, horth cBits, zero_add, ← Finset.mul_sum]
  -- 3. Express `A.acceptProb n ((dualCommit C).commitState b n)` via `amp`
  have haccept (b : Bool) :
      A.acceptProb n ((dualCommit C).commitState b n) =
        (1 / 2 : ℝ) * ∑ cBits : Fin c → Bool, ∑ w : Fin ((1 + r) + a) → Bool,
          if w ⟨0, by omega⟩ = true then
            ‖amp false cBits w + (if b then (-1 : ℂ) else 1) * amp true cBits w‖ ^ 2
          else 0 := by
    rw [NonUniformQPTDistinguisher.acceptProb_eq_outputState,
      NonUniformQPTAdversary.outputState_eq, CanonicalBitCommitment.commitState_eq]
    let slice (cBits : Fin c → Bool) : Qubits (1 + r) :=
      WithLp.toLp 2 fun br =>
        ((dualCommit C).commitPure b n).ofLp
          ((splitBitsEquiv (1 + r) (c + 1)).symm
            (br, (splitBitsEquiv c 1).symm (cBits, fun _ => false)))
    have hpt_eq :
        partialTraceSuffix (1 + r) (c + 1) (pureState ((dualCommit C).commitPure b n)) =
          ∑ cBits : Fin c → Bool, pureState (slice cBits) := by
      ext br₁ br₂
      simp only [partialTraceSuffix_apply, pureState_apply, Matrix.sum_apply, slice]
      rw [sum_split_right1]
      refine Finset.sum_congr rfl fun cBits _ => ?_
      rw [Fintype.sum_bool]
      have htrue_zero (br : Fin (1 + r) → Bool) :
          ((dualCommit C).commitPure b n).ofLp
            ((splitBitsEquiv (1 + r) (c + 1)).symm
              (br, (splitBitsEquiv c 1).symm (cBits, fun _ => true))) = 0 := by
        have hbr : br = (splitBitsEquiv 1 r).symm
            (fun _ => (splitBitsEquiv 1 r br).1 0, (splitBitsEquiv 1 r br).2) := by
          have : (fun _ : Fin 1 => (splitBitsEquiv 1 r br).1 0) = (splitBitsEquiv 1 r br).1 :=
            funext fun i => by fin_cases i; rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hbr, dualCommit_commitPure_split]; simp
      rw [htrue_zero br₁, zero_mul, zero_add]
    rw [hpt_eq, Matrix.mul_sum, Matrix.sum_mul]
    simp only [POVM.densityProb, Matrix.mul_sum, trace_sum, Complex.re_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cBits _ => ?_
    let outVec : Qubits (A.totalWires n) :=
      WithLp.toLp 2 ((A.execIsometry n) *ᵥ (slice cBits).ofLp)
    have hconj_pure : A.execIsometry n * pureState (slice cBits) * (A.execIsometry n)ᴴ =
        pureState outVec := by
      ext w₁ w₂
      simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, outVec, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun br₂ _ => Finset.sum_congr rfl fun br₁ _ => by ring
    rw [hconj_pure, ← POVM.densityProb, measBit0POVM_densityProb_true]
    have hout_apply (w : Fin ((1 + r) + a) → Bool) :
        outVec.ofLp w =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (amp false cBits w + (if b then (-1 : ℂ) else 1) * amp true cBits w) := by
      have hvec :
          outVec.ofLp w =
            ∑ q : Fin ((1 + r) + a) → Bool,
              WA w q * ((slice cBits).ofLp (splitBitsEquiv (1 + r) a q).1 *
                (A.auxState n).ofLp (splitBitsEquiv (1 + r) a q).2) := by
        simp only [outVec, NonUniformQPTAdversary.execIsometry_eq, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, reindexMatrix_apply, appendPureIsometry_apply, Finset.sum_mul]
        dsimp only [r, a]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [← (splitBitsEquiv (1 + C.rWires n) (A.adviceWires n + A.ancWires n)).symm.sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single
          ((splitBitsEquiv (1 + C.rWires n) (A.adviceWires n + A.ancWires n)).symm p)
          (fun q _ hq => Finset.sum_eq_zero fun br _ => by simp [hq])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single p.1
          (fun br _ hbr => by simp [Ne.symm hbr])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte, Equiv.apply_symm_apply, WA]; ring
      rw [hvec, ← (splitBitsEquiv (1 + r) a).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      rw [sum_split_left1, Fintype.sum_bool]
      have hslice (bit : Bool) (rBits : Fin r → Bool) :
          (slice cBits).ofLp ((splitBitsEquiv 1 r).symm (fun _ => bit, rBits)) =
            (if bit then (if b then (-1 : ℂ) else 1) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (C.commitPure bit n).ofLp ((splitBitsEquiv c r).symm (cBits, rBits)) := by
        simp only [slice, c, r, dualCommit_commitPure_split]
        cases bit <;> simp
      simp_rw [hslice]
      simp only [amp, Bool.false_eq_true, ↓reduceIte, one_mul, mul_add, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun rBits _ => Finset.sum_congr rfl fun aux _ => by ring
      · refine Finset.sum_congr rfl fun rBits _ => Finset.sum_congr rfl fun aux _ => by ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ⟨0, A.totalWires_pos n⟩ = true
    · simp only [hw, ↓reduceIte]
      rw [hout_apply w, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))), inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, mul_zero]
  -- 4. Combine (2) and (3) via `‖u + v‖^2 - ‖u - v‖^2 = 4 * Re(star v * u)`
  have hdiff :
      A.acceptProb n ((dualCommit C).commitState false n) -
        A.acceptProb n ((dualCommit C).commitState true n) =
      -(inner ℂ (mkZ true)
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (bindingMatrix (C.commitPure false n) (C.commitPure true n) (B.unitary n).1)
            (mkZ false))).re := by
    rw [haccept false, haccept true, hbind_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, neg_neg, Complex.re_sum]
    have hmul_sum :
        (1 / 2 : ℝ) * ∑ cBits : Fin c → Bool,
          ((∑ w : Fin ((1 + r) + a) → Bool,
              if w ⟨0, by omega⟩ = true then ‖amp false cBits w + amp true cBits w‖ ^ 2 else 0) -
            (∑ w : Fin ((1 + r) + a) → Bool,
              if w ⟨0, by omega⟩ = true then ‖amp false cBits w + -amp true cBits w‖ ^ 2 else 0)) =
        2 * ∑ cBits : Fin c → Bool, ∑ w : Fin ((1 + r) + a) → Bool,
          (if w ⟨0, by omega⟩ = true then
            star (amp true cBits w) * amp false cBits w else 0).re := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cBits _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs
      · have hpar (u v : ℂ) : ‖u + v‖ ^ 2 - ‖u + -v‖ ^ 2 = 4 * (star v * u).re := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
            Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        rw [hpar]
        ring
      · simp
    exact hmul_sum
  rw [hdiff, abs_neg]
  calc |(inner ℂ (mkZ true)
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (bindingMatrix (C.commitPure false n) (C.commitPure true n) (B.unitary n).1)
            (mkZ false))).re|
      ≤ ‖inner ℂ (mkZ true)
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (bindingMatrix (C.commitPure false n) (C.commitPure true n) (B.unitary n).1)
            (mkZ false))‖ := Complex.abs_re_le_norm _
    _ ≤ bindingNorm (C.commitPure false n) (C.commitPure true n) (B.unitary n).1 :=
        norm_inner_bindingMatrix_le _ _ _ (hnorm_mkZ true) (hnorm_mkZ false)
    _ ≤ (δ n : ℝ) := hn

end FlavorConversion

/-- Lemma 2 (`lem:flavor_conversion`, `main.tex:1198`): flavor conversion for canonical quantum bit
commitments. Any statistically `ε`-hiding and computationally binding canonical commitment scheme
yields a computationally hiding and statistically `√ε`-binding scheme. -/
theorem flavor_conversion {C : CanonicalBitCommitment} {ε : ℕ → ℝ}
    (hHide : C.IsStatHidingEps ε) (hBind : C.IsCompBinding) :
    ∃ C' : CanonicalBitCommitment,
      C'.IsCompHiding ∧ C'.IsStatBindingEps (fun n => Real.sqrt (ε n)) := by
  refine ⟨dualCommit C, dualCommit_isCompHiding C hBind, ?_⟩
  have hTD := (C.isStatHidingEps_iff_traceDistance ε).mp hHide
  intro zWires _ U
  filter_upwards [hTD] with n hn
  have hbn := dualCommit_bindingNorm_le_traceDistance C n (zWires n) (U n)
  have htd_le1 : traceDistance (C.commitState false n) (C.commitState true n) ≤ 1 :=
    traceDistance_le_one (C.isDensityMatrix_commitState false n)
      (C.isDensityMatrix_commitState true n)
  have htd_nn : 0 ≤ traceDistance (C.commitState false n) (C.commitState true n) :=
    traceDistance_nonneg _ _
  have htd_le_sqrt :
      traceDistance (C.commitState false n) (C.commitState true n) ≤ Real.sqrt (ε n) := by
    have hsq : traceDistance (C.commitState false n) (C.commitState true n) ^ 2 ≤ ε n := by
      nlinarith
    calc traceDistance (C.commitState false n) (C.commitState true n)
        = Real.sqrt (traceDistance (C.commitState false n) (C.commitState true n) ^ 2) :=
          (Real.sqrt_sq htd_nn).symm
      _ ≤ Real.sqrt (ε n) := Real.sqrt_le_sqrt hsq
  exact hbn.trans htd_le_sqrt

/-! ### Corollary 1 (`cor:com_to_EFI`): Stat-Hiding, Comp-Binding Commitments → EFI Pairs -/

/-- Corollary 1 (`cor:com_to_EFI`, `main.tex:1204`): if there exists a canonical quantum bit
commitment scheme that is statistically `(1 - 1 / poly(λ))`-hiding and computationally binding,
then EFI pairs exist. -/
theorem exists_efiPair_of_statHiding_compBinding
    {C : CanonicalBitCommitment} {p : ℕ → ℕ}
    (hp_poly : PolynomiallyBounded p) (hp_pos : ∀ n, 0 < p n)
    (hHide : C.IsStatHidingEps (fun n => 1 - 1 / (p n : ℝ)))
    (hBind : C.IsCompBinding) :
    Nonempty EFIPair := by
  obtain ⟨C', hC'_hide, hC'_bind⟩ := flavor_conversion hHide hBind
  rw [exists_efiPair_iff_exists_compHiding_statBinding]
  refine ⟨C', hC'_hide, fun n => 2 * p n, (PolynomiallyBounded.const 2).mul hp_poly,
    fun n => Nat.mul_pos (by omega) (hp_pos n), ?_⟩
  intro zWires hz U
  filter_upwards [hC'_bind zWires hz U] with n hn
  refine hn.trans ?_
  have hp1 : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp_pos n
  have hrhs_nn : 0 ≤ 1 - 1 / ((2 * p n : ℕ) : ℝ) := by
    push_cast
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hsq : 1 - 1 / (p n : ℝ) ≤ (1 - 1 / ((2 * p n : ℕ) : ℝ)) ^ 2 := by
    push_cast
    have h1 : (1 - 1 / (2 * (p n : ℝ))) ^ 2 =
        1 - 1 / (p n : ℝ) + (1 / (2 * (p n : ℝ))) ^ 2 := by ring
    have h2 : 0 ≤ (1 / (2 * (p n : ℝ))) ^ 2 := sq_nonneg _
    linarith
  calc Real.sqrt (1 - 1 / (p n : ℝ))
      ≤ Real.sqrt ((1 - 1 / ((2 * p n : ℕ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 - 1 / ((2 * p n : ℕ) : ℝ) := Real.sqrt_sq hrhs_nn

end Papers.arxiv_2404_13699
