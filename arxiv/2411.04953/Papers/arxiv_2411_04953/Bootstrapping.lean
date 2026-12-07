module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.GridConstruction
public import Papers.arxiv_2411_04953.ExactSymmetric
public import Papers.arxiv_2411_04953.UnitarySynthesis
import TauCeti.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bootstrapping Weak Parity Gates: Theorems 1 and 2 and `BQTC^0 = BQNC^0_{wf}`

This module formalizes the bootstrapping corollaries of Theorem `GRID` from Daniel Grier and
Jackson Morris, *"Quantum Threshold is Powerful"* (`arXiv:2411.04953`, Section 1 & Section 3,
`main.tex:93-108, 400-411`):

1. **Nekomata target-subset & ancilla-padding lemmas**: any `ε`-approximate `N`-nekomata is also
   an `ε`-approximate `n`-nekomata for `n ≤ N` (`main.tex:410`), and tensoring with `|0^a⟩`
   preserves `IsApproxNekomata`.
2. **Theorem 1 (`thm:intro_main`) & Corollary `BQTC^0 = BQNC^0_{wf}` (`main.tex:93-96, 400-411`)**:
   instantiating Theorem `GRID` with the central Hamming slice `exactWeightSet (2K) K` (whose phase
   gate is exact depth-`2` in `QTC`) yields poly-size constant-depth `QTC^0` circuits approximating
   `Fanout_n` to arbitrary `1 / (prec + 1)` operator-norm error, and hence `BQTC 0 = BQNCwf 0`.
3. **Theorem 2 (`thm:intro_general`, `main.tex:105-108`)**: for any parity-restricted family
   `{S_m}` with `c₁ 2^m / (m + 1)^{d₁} ≤ |S_m| ≤ c₂ 2^m / (m + 1)^{d₂}` (`c₁, c₂ > 0`, `1 ≤ d₂`),
   constant-depth poly-size `QAC_{{S_m}}` circuits approximate `Fanout_n` to arbitrary
   `1 / (prec + 1)` precision, and `BQNCwf 0 ⊆ BoundedErrorClass (qacParityFamilyGates S) 0`.

## Main definitions

* `reindexQubits`: isometric reindexing of `Qubits a` along any equivalence `Fin a ≃ Fin b`.

## Main results

* `isApproxNekomata_of_le`, `isApproxNekomata_embedZero`: nekomata monotonicity and padding.
* `exists_poly_approx_fanout_qtc`, `bqtc_zero_eq_bqncWf_zero`, `theorem_intro_main`: Theorem 1 and
  Corollary `BQTC^0 = BQNC^0_{wf}`.
* `exists_poly_approx_fanout_qacFamily`, `theorem_intro_general`: Theorem 2 for `|S_m| = Θ(2^m /
  poly(m))`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Isometric Qubit Reindexing and Nekomata Padding -/

/-- Reindex an `a`-qubit state along an equivalence `e : Fin a ≃ Fin b`. -/
noncomputable def reindexQubits {a b : ℕ} (e : Fin a ≃ Fin b) : Qubits a ≃ₗᵢ[ℂ] Qubits b where
  toFun φ := WithLp.toLp 2 fun y => φ.ofLp (y ∘ e)
  invFun φ := WithLp.toLp 2 fun x => φ.ofLp (x ∘ e.symm)
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp
  left_inv φ := by
    ext x
    change φ.ofLp ((x ∘ e.symm) ∘ e) = φ.ofLp x
    exact congrArg φ.ofLp (funext fun i => by simp)
  right_inv φ := by
    ext y
    change φ.ofLp ((y ∘ e) ∘ e.symm) = φ.ofLp y
    exact congrArg φ.ofLp (funext fun i => by simp)
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 fun y : Fin b → Bool => φ.ofLp (y ∘ e) : Qubits b)‖ ^ 2 =
        ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun _ => rfl
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

theorem reindexQubits_apply {a b : ℕ} (e : Fin a ≃ Fin b) (φ : Qubits a) (y : Fin b → Bool) :
    (reindexQubits e φ).ofLp y = φ.ofLp (y ∘ e) := by
  simp [reindexQubits]

theorem reindexQubits_trans {a b c : ℕ} (e₁ : Fin a ≃ Fin b) (e₂ : Fin b ≃ Fin c)
    (φ : Qubits a) :
    reindexQubits (e₁.trans e₂) φ = reindexQubits e₂ (reindexQubits e₁ φ) := by
  ext y; simp [reindexQubits_apply]; rfl

theorem eval_mapWires_equiv_zero {a b : ℕ} (e : Fin a ≃ Fin b) (C : LayeredCircuit a) :
    (C.mapWires e.toEmbedding).eval (ket fun _ => false) =
      reindexQubits e (C.eval (ket fun _ => false)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply (C.mapWires e.toEmbedding), LayeredCircuit.matrix_mapWires,
    reindexQubits_apply, LayeredCircuit.eval_ket_apply C]
  have hA : AgreeOff e.toEmbedding y (fun _ => false) := fun q hq =>
    absurd (hq (e.symm q)) (by simp)
  rw [ite_eq_left hA]
  rfl

theorem isApproxNekomata_mono {n m : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {φ : Qubits (n + m)}
    (hφ : IsApproxNekomata n m ε₁ φ) : IsApproxNekomata n m ε₂ φ := by
  obtain ⟨ν, hν, hfid⟩ := isApproxNekomata_iff.mp hφ
  exact isApproxNekomata_iff.mpr ⟨ν, hν, by linarith⟩

/-- Any `ε`-approximate `N`-nekomata on `N + M` qubits is also an `ε`-approximate `n`-nekomata
for any `n ≤ N` ("any `n^c`-nekomata is an `n`-nekomata", `main.tex:410`). -/
theorem isApproxNekomata_of_le {n N M : ℕ} (hle : n ≤ N) {ε : ℝ} {φ : Qubits (N + M)}
    (hφ : IsApproxNekomata N M ε φ) :
    let e : Fin (N + M) ≃ Fin (n + ((N - n) + M)) := finCongr (by omega)
    IsApproxNekomata n ((N - n) + M) ε (reindexQubits e φ) := by
  intro e
  obtain ⟨ν, hν, hfid⟩ := isApproxNekomata_iff.mp hφ
  obtain ⟨σ, ψ₀, ψ₁, h₀, h₁, hνeq⟩ := isNekomata_iff.mp hν
  let ψ₀' : Qubits ((N - n) + M) := tensorQubits (ket fun _ : Fin (N - n) => false) ψ₀
  let ψ₁' : Qubits ((N - n) + M) := tensorQubits (ket fun _ : Fin (N - n) => true) ψ₁
  have h₀' : ‖ψ₀'‖ = 1 := by simp [ψ₀', norm_tensorQubits, norm_ket, h₀]
  have h₁' : ‖ψ₁'‖ = 1 := by simp [ψ₁', norm_tensorQubits, norm_ket, h₁]
  refine isApproxNekomata_iff.mpr ⟨reindexQubits e ν, isNekomata_iff.mpr
    ⟨e.symm.trans (σ.trans e), ψ₀', ψ₁', h₀', h₁', ?_⟩, ?_⟩
  · ext y
    rw [permuteQubits_apply, reindexQubits_apply]
    have hcomp : ((y ∘ (e.symm.trans (σ.trans e))) ∘ e) = (y ∘ e) ∘ σ := by
      funext k; simp
    rw [hcomp, ← permuteQubits_apply σ ν, hνeq, mkNekomata_eq, mkNekomata_eq]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      tensorQubits_apply, ψ₀', ψ₁', ket_apply]
    congr 1; congr 1
    · have hiff : ((fun i : Fin N => (y ∘ e) (Fin.castAdd M i)) = fun _ => false) ↔
          ((fun i : Fin n => y (Fin.castAdd ((N - n) + M) i)) = fun _ => false) ∧
          ((fun i : Fin (N - n) => y (Fin.natAdd n (Fin.castAdd M i))) = fun _ => false) := by
        constructor
        · intro h
          refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · have hi := congrFun h ⟨i.1, by omega⟩
            have hidx : e (Fin.castAdd M ⟨i.1, by omega⟩) = Fin.castAdd ((N - n) + M) i :=
              Fin.ext (by simp [e, finCongr])
            change y (e (Fin.castAdd M ⟨i.1, by omega⟩)) = false at hi
            rwa [hidx] at hi
          · have hi := congrFun h ⟨n + i.1, by omega⟩
            have hidx : e (Fin.castAdd M ⟨n + i.1, by omega⟩) =
                Fin.natAdd n (Fin.castAdd M i) := Fin.ext (by simp [e, finCongr])
            change y (e (Fin.castAdd M ⟨n + i.1, by omega⟩)) = false at hi
            rwa [hidx] at hi
        · rintro ⟨h1, h2⟩; funext i
          by_cases hi : i.1 < n
          · have h1i := congrFun h1 ⟨i.1, hi⟩
            have hidx : e (Fin.castAdd M i) = Fin.castAdd ((N - n) + M) ⟨i.1, hi⟩ :=
              Fin.ext (by simp [e, finCongr])
            change y (e (Fin.castAdd M i)) = false
            rw [hidx]; exact h1i
          · have h2i := congrFun h2 ⟨i.1 - n, by omega⟩
            have hidx : e (Fin.castAdd M i) = Fin.natAdd n (Fin.castAdd M ⟨i.1 - n, by omega⟩) :=
              Fin.ext (by simp [e, finCongr]; omega)
            change y (e (Fin.castAdd M i)) = false
            rw [hidx]; exact h2i
      have htail : (fun j : Fin M => (y ∘ e) (Fin.natAdd N j)) =
          (fun j : Fin M => y (Fin.natAdd n (Fin.natAdd (N - n) j))) :=
        funext fun j => congrArg y (Fin.ext (by simp [e, finCongr]; omega))
      rw [htail]
      by_cases hA : (fun i : Fin n => y (Fin.castAdd ((N - n) + M) i)) = fun _ => false <;>
      by_cases hB : (fun i : Fin (N - n) => y (Fin.natAdd n (Fin.castAdd M i))) = fun _ => false
      · rw [ite_eq_left (hiff.mpr ⟨hA, hB⟩), ite_eq_left hA, ite_eq_left hB]; ring
      · rw [ite_eq_right (fun h => hB (hiff.mp h).2), ite_eq_left hA, ite_eq_right hB]; ring
      · rw [ite_eq_right (fun h => hA (hiff.mp h).1), ite_eq_right hA]; ring
      · rw [ite_eq_right (fun h => hA (hiff.mp h).1), ite_eq_right hA]; ring
    · have hiff : ((fun i : Fin N => (y ∘ e) (Fin.castAdd M i)) = fun _ => true) ↔
          ((fun i : Fin n => y (Fin.castAdd ((N - n) + M) i)) = fun _ => true) ∧
          ((fun i : Fin (N - n) => y (Fin.natAdd n (Fin.castAdd M i))) = fun _ => true) := by
        constructor
        · intro h
          refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · have hi := congrFun h ⟨i.1, by omega⟩
            have hidx : e (Fin.castAdd M ⟨i.1, by omega⟩) = Fin.castAdd ((N - n) + M) i :=
              Fin.ext (by simp [e, finCongr])
            change y (e (Fin.castAdd M ⟨i.1, by omega⟩)) = true at hi
            rwa [hidx] at hi
          · have hi := congrFun h ⟨n + i.1, by omega⟩
            have hidx : e (Fin.castAdd M ⟨n + i.1, by omega⟩) =
                Fin.natAdd n (Fin.castAdd M i) := Fin.ext (by simp [e, finCongr])
            change y (e (Fin.castAdd M ⟨n + i.1, by omega⟩)) = true at hi
            rwa [hidx] at hi
        · rintro ⟨h1, h2⟩; funext i
          by_cases hi : i.1 < n
          · have h1i := congrFun h1 ⟨i.1, hi⟩
            have hidx : e (Fin.castAdd M i) = Fin.castAdd ((N - n) + M) ⟨i.1, hi⟩ :=
              Fin.ext (by simp [e, finCongr])
            change y (e (Fin.castAdd M i)) = true
            rw [hidx]; exact h1i
          · have h2i := congrFun h2 ⟨i.1 - n, by omega⟩
            have hidx : e (Fin.castAdd M i) = Fin.natAdd n (Fin.castAdd M ⟨i.1 - n, by omega⟩) :=
              Fin.ext (by simp [e, finCongr]; omega)
            change y (e (Fin.castAdd M i)) = true
            rw [hidx]; exact h2i
      have htail : (fun j : Fin M => (y ∘ e) (Fin.natAdd N j)) =
          (fun j : Fin M => y (Fin.natAdd n (Fin.natAdd (N - n) j))) :=
        funext fun j => congrArg y (Fin.ext (by simp [e, finCongr]; omega))
      rw [htail]
      by_cases hA : (fun i : Fin n => y (Fin.castAdd ((N - n) + M) i)) = fun _ => true <;>
      by_cases hB : (fun i : Fin (N - n) => y (Fin.natAdd n (Fin.castAdd M i))) = fun _ => true
      · rw [ite_eq_left (hiff.mpr ⟨hA, hB⟩), ite_eq_left hA, ite_eq_left hB]; ring
      · rw [ite_eq_right (fun h => hB (hiff.mp h).2), ite_eq_left hA, ite_eq_right hB]; ring
      · rw [ite_eq_right (fun h => hA (hiff.mp h).1), ite_eq_right hA]; ring
      · rw [ite_eq_right (fun h => hA (hiff.mp h).1), ite_eq_right hA]; ring
  · rw [(reindexQubits e).inner_map_map]; exact hfid

/-- Tensoring a state with `|0^a⟩` preserves `IsApproxNekomata`. -/
theorem isApproxNekomata_embedZero {n m a : ℕ} {ε : ℝ} {φ : Qubits (n + m)}
    (hφ : IsApproxNekomata n m ε φ) :
    let e : Fin ((n + m) + a) ≃ Fin (n + (m + a)) := finCongr (add_assoc n m a)
    IsApproxNekomata n (m + a) ε (reindexQubits e (embedZero (a := a) φ)) := by
  intro e
  obtain ⟨ν, hν, hfid⟩ := isApproxNekomata_iff.mp hφ
  obtain ⟨σ, ψ₀, ψ₁, h₀, h₁, hνeq⟩ := isNekomata_iff.mp hν
  let σExt : Equiv.Perm (Fin ((n + m) + a)) :=
    { toFun := fun q => if h : q.1 < n + m then Fin.castAdd a (σ ⟨q.1, h⟩) else q
      invFun := fun q => if h : q.1 < n + m then Fin.castAdd a (σ.symm ⟨q.1, h⟩) else q
      left_inv := fun q => by
        dsimp only
        by_cases h : q.1 < n + m
        · rw [dite_eq_left h, dite_eq_left (by simp [(σ ⟨q.1, h⟩).isLt])]; ext; simp
        · rw [dite_eq_right h, dite_eq_right h]
      right_inv := fun q => by
        dsimp only
        by_cases h : q.1 < n + m
        · rw [dite_eq_left h, dite_eq_left (by simp [(σ.symm ⟨q.1, h⟩).isLt])]; ext; simp
        · rw [dite_eq_right h, dite_eq_right h] }
  let ψ₀' : Qubits (m + a) := embedZero (a := a) ψ₀
  let ψ₁' : Qubits (m + a) := embedZero (a := a) ψ₁
  have h₀' : ‖ψ₀'‖ = 1 := by rw [norm_embedZero, h₀]
  have h₁' : ‖ψ₁'‖ = 1 := by rw [norm_embedZero, h₁]
  refine isApproxNekomata_iff.mpr ⟨reindexQubits e (embedZero (a := a) ν),
    isNekomata_iff.mpr ⟨e.symm.trans (σExt.trans e), ψ₀', ψ₁', h₀', h₁', ?_⟩, ?_⟩
  · ext y
    rw [permuteQubits_apply, reindexQubits_apply, embedZero_apply, mkNekomata_eq]
    have hcomp : ((y ∘ (e.symm.trans (σExt.trans e))) ∘ e) = (y ∘ e) ∘ σExt := by
      funext k; simp
    rw [hcomp]
    have hA_iff : AgreeOff (firstEmb (n + m) a) ((y ∘ e) ∘ σExt) (fun _ => false) ↔
        AgreeOff (firstEmb m a) (fun j => y (Fin.natAdd n j)) (fun _ => false) := by
      constructor
      · intro hA q hq
        have hge : m ≤ q.1 := by
          by_contra hlt; push Not at hlt
          exact hq ⟨q.1, hlt⟩ (Fin.ext (by rw [firstEmb_apply]; rfl))
        have hnot : ∀ i : Fin (n + m),
            firstEmb (n + m) a i ≠ Fin.natAdd (n + m) ⟨q.1 - m, by omega⟩ :=
          fun i hi => by have hv := congrArg Fin.val hi; simp [firstEmb_apply] at hv; omega
        have h1 := hA (Fin.natAdd (n + m) ⟨q.1 - m, by omega⟩) hnot
        have hsig : σExt (Fin.natAdd (n + m) ⟨q.1 - m, by omega⟩) =
            Fin.natAdd (n + m) ⟨q.1 - m, by omega⟩ := by
          dsimp only [σExt, Equiv.coe_fn_mk]; rw [dite_eq_right (by simp)]
        rw [Function.comp_apply, hsig, Function.comp_apply] at h1
        have heq : e (Fin.natAdd (n + m) ⟨q.1 - m, by omega⟩) = Fin.natAdd n q :=
          Fin.ext (by simp [e, finCongr]; omega)
        rwa [heq] at h1
      · intro hA q hq
        have hge : n + m ≤ q.1 := by
          by_contra hlt; push Not at hlt
          exact hq ⟨q.1, hlt⟩ (Fin.ext (by rw [firstEmb_apply]; rfl))
        have hsig : σExt q = q := by
          dsimp only [σExt, Equiv.coe_fn_mk]; rw [dite_eq_right (by omega)]
        rw [Function.comp_apply, hsig, Function.comp_apply]
        have hnot : ∀ i : Fin m, firstEmb m a i ≠ ⟨q.1 - n, by omega⟩ := fun i hi => by
          have hv := congrArg Fin.val hi; simp [firstEmb_apply] at hv; omega
        have h1 := hA ⟨q.1 - n, by omega⟩ hnot
        have heq : e q = Fin.natAdd n ⟨q.1 - n, by omega⟩ := Fin.ext (by simp [e, finCongr]; omega)
        rwa [heq]
    by_cases hA : AgreeOff (firstEmb m a) (fun j => y (Fin.natAdd n j)) (fun _ => false)
    · rw [ite_eq_left (hA_iff.mpr hA)]
      have hfirst : (((y ∘ e) ∘ σExt) ∘ firstEmb (n + m) a) =
          (fun k : Fin (n + m) => y (e (Fin.castAdd a k))) ∘ σ := by
        funext k
        simp only [Function.comp_apply, σExt, Equiv.coe_fn_mk, firstEmb_apply]
        rw [dite_eq_left (by simp [k.isLt])]
        exact congrArg y (Fin.ext (by simp [e, finCongr]))
      rw [hfirst, ← permuteQubits_apply σ ν, hνeq, mkNekomata_eq]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        tensorQubits_apply, ψ₀', ψ₁', embedZero_apply, ite_eq_left hA]
      have h1 : (fun i : Fin n => y (e (Fin.castAdd a (Fin.castAdd m i)))) =
          fun i : Fin n => y (Fin.castAdd (m + a) i) :=
        funext fun i => congrArg y (Fin.ext (by simp [e, finCongr]))
      have h2 : (fun j : Fin m => y (e (Fin.castAdd a (Fin.natAdd n j)))) =
          (fun j => y (Fin.natAdd n j)) ∘ firstEmb m a :=
        funext fun j => congrArg y (Fin.ext (by simp [e, finCongr, firstEmb_apply]))
      rw [h1, h2]
    · rw [ite_eq_right (fun h => hA (hA_iff.mp h))]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        tensorQubits_apply, ψ₀', ψ₁', embedZero_apply, ite_eq_right hA, mul_zero, add_zero]
  · rw [(reindexQubits e).inner_map_map, embedZero_eq_embedState, embedZero_eq_embedState,
      (embedState (firstEmb (n + m) a) (fun _ => false)).inner_map_map]
    exact hfid

/-! ### Exact Gate-Set Translation Helpers for `QTC` and `QAC` -/

/-- Exact uniform constant-depth simulation of any `qacParityRestrictedGates (exactWeightSet N k)`
circuit (`k < N`) over `qtcGates` (`depth ≤ dMult * C.depth`, `size ≤ sMult * C.size`,
`anc ≤ C.size`). -/
private theorem exact_sim_qacExactWeight_over_qtc :
    ∃ (dMult sMult : ℕ),
      ∀ {N k : ℕ} (_hk : k < N) {w : ℕ} (C : LayeredCircuit w),
        C.IsOver (qacParityRestrictedGates (exactWeightSet N k)) →
        ∃ (a : ℕ) (D : LayeredCircuit (w + a)),
          a ≤ C.size ∧
          D.depth ≤ dMult * C.depth ∧
          D.size ≤ sMult * C.size ∧
          D.IsOver qtcGates ∧
          ExactImplements C.matrix D := by
  obtain ⟨d2, s2, h2⟩ := exists_exact_of_hasCNOT hasCNOT_qtcGates (k := 2) (by norm_num)
  let dMax := max 2 d2
  let sMax := max 2 s2
  refine ⟨dMax, sMax, fun {N k} hk {w} C hOver => ?_⟩
  classical
  let ancFn : ∀ {m : ℕ}, Gate m → ℕ :=
    fun {m} U => if ∃ h : m = N, h ▸ U = parityRestrictedGate (exactWeightSet N k) then 1 else 0
  have hchoose : ∀ {m : ℕ} (U : Gate m)
      (hU : (⟨m, U⟩ : Σ k, Gate k) ∈ qacParityRestrictedGates (exactWeightSet N k)),
      ∃ D : LayeredCircuit (m + ancFn U),
        D.depth ≤ dMax ∧ D.size ≤ sMax ∧ D.IsOver qtcGates ∧ ExactImplements U D := by
    intro m U hU
    dsimp only [ancFn]
    by_cases hS : ∃ h : m = N, h ▸ U = parityRestrictedGate (exactWeightSet N k)
    · rw [ite_eq_left hS]
      rcases hS with ⟨rfl, rfl⟩
      exact ⟨exactWeightPhaseCircuit m k,
        by rw [depth_exactWeightPhaseCircuit]; exact le_max_left _ _,
        by rw [size_exactWeightPhaseCircuit]; exact le_max_left _ _,
        isOver_exactWeightPhaseCircuit hk, exactImplements_exactWeightPhaseCircuit m k⟩
    · rw [ite_eq_right hS]
      rcases hU with hqac | (hqnc | hUs)
      · rcases hqac with h1 | ⟨r, hr⟩
        · have hm1 : m = 1 := mem_singleQubitGates_iff.mp h1
          subst hm1
          refine ⟨LayeredCircuit.singleQubitGate U 0, by simp [dMax], by simp [sMax],
            LayeredCircuit.isOver_singleQubitGate _ _ _, exactImplements_iff.mpr fun ψ => ?_⟩
          rw [LayeredCircuit.eval_eq_unitaryEquiv, embedZero_zero, embedZero_zero]
          congr 2; apply Subtype.ext; ext a b
          rw [singleQubitGate_matrix,
            ite_eq_left (fun (j : Fin (1 + 0)) hj => absurd (Fin.ext (by omega) : j = 0) hj)]
          have ha : (fun _ : Fin 1 => a 0) = a := funext fun i => congrArg a (Fin.ext (by omega))
          have hb : (fun _ : Fin 1 => b 0) = b := funext fun i => congrArg b (Fin.ext (by omega))
          rw [ha, hb]
        · cases hr
          obtain ⟨D, hd, hs, ho, hm⟩ := exists_exact_genToffoli_over_qtcGates r
          refine ⟨D, by omega, by omega, ho, exactImplements_iff.mpr fun ψ => ?_⟩
          rw [LayeredCircuit.eval_eq_unitaryEquiv, hm, embedZero_zero, embedZero_zero]
      · rcases mem_qncGates_iff.mp hqnc with hm1 | hm2
        · subst hm1
          refine ⟨LayeredCircuit.singleQubitGate U 0, by simp [dMax], by simp [sMax],
            LayeredCircuit.isOver_singleQubitGate _ _ _, exactImplements_iff.mpr fun ψ => ?_⟩
          rw [LayeredCircuit.eval_eq_unitaryEquiv, embedZero_zero, embedZero_zero]
          congr 2; apply Subtype.ext; ext a b
          rw [singleQubitGate_matrix,
            ite_eq_left (fun (j : Fin (1 + 0)) hj => absurd (Fin.ext (by omega) : j = 0) hj)]
          have ha : (fun _ : Fin 1 => a 0) = a := funext fun i => congrArg a (Fin.ext (by omega))
          have hb : (fun _ : Fin 1 => b 0) = b := funext fun i => congrArg b (Fin.ext (by omega))
          rw [ha, hb]
        · subst hm2
          obtain ⟨D, hd, hs, ho, hm⟩ := h2 U
          refine ⟨D, hd.trans (le_max_right _ _), hs.trans (le_max_right _ _), ho,
            exactImplements_iff.mpr fun ψ => ?_⟩
          rw [LayeredCircuit.eval_eq_unitaryEquiv, hm, embedZero_zero, embedZero_zero]
      · exfalso
        rw [Set.mem_singleton_iff] at hUs
        exact hS ⟨congrArg Sigma.fst hUs, by cases hUs; rfl⟩
  let spec : GateSimSpec (qacParityRestrictedGates (exactWeightSet N k)) qtcGates dMax sMax 1 0 :=
    { anc := fun U _ => ancFn U
      circ := fun U hU => (hchoose U hU).choose
      anc_le := fun U _ => by dsimp only [ancFn]; split_ifs <;> omega
      depth_le := fun U hU => (hchoose U hU).choose_spec.1
      size_le := fun U hU => (hchoose U hU).choose_spec.2.1
      isOver := fun U hU => (hchoose U hU).choose_spec.2.2.1
      approx := fun U hU => (hchoose U hU).choose_spec.2.2.2.toApprox le_rfl }
  refine ⟨C.size * 1, substituteLayered spec C hOver, by omega, ?_, ?_,
    isOver_substituteLayered spec C hOver, exactImplements_substituteLayered spec C hOver⟩
  · have h := depth_substituteLayered_le spec C hOver
    linarith
  · have h := size_substituteLayered_le spec C hOver
    linarith

/-- Composing an `ε`-approximate implementation `Fcirc` with an exact simulation `Fqtc` of
`Fcirc.matrix` preserves operator-norm error `ε` after reassociating ancillas. -/
theorem approxImplements_comp_exact {n a₁ a₂ : ℕ} {U : Gate n} {ε : ℝ}
    {C : LayeredCircuit (n + a₁)} {D : LayeredCircuit ((n + a₁) + a₂)}
    (hC : ApproxImplements U C ε) (hD : ExactImplements C.matrix D) :
    let e : Fin ((n + a₁) + a₂) ≃ Fin (n + (a₁ + a₂)) := finCongr (add_assoc n a₁ a₂)
    ApproxImplements U (D.mapWires e.toEmbedding) ε := by
  intro e
  rw [approxImplements_iff] at hC ⊢
  intro ψ
  have hAssoc (φ : Qubits n) :
      embedZero (a := a₁ + a₂) φ =
        reindexQubits e (embedZero (a := a₂) (embedZero (a := a₁) φ)) := by
    ext y
    rw [embedZero_apply, reindexQubits_apply, embedZero_apply, embedZero_apply]
    have hA_iff : AgreeOff (firstEmb n (a₁ + a₂)) y (fun _ => false) ↔
        AgreeOff (firstEmb (n + a₁) a₂) (y ∘ e) (fun _ => false) ∧
        AgreeOff (firstEmb n a₁) ((y ∘ e) ∘ firstEmb (n + a₁) a₂) (fun _ => false) := by
      constructor
      · intro hA
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · have hge : n + a₁ ≤ q.1 := by
            by_contra hlt; push Not at hlt
            exact hq ⟨q.1, hlt⟩ (Fin.ext (by rw [firstEmb_apply]; rfl))
          have hnot : ∀ i : Fin n, firstEmb n (a₁ + a₂) i ≠ e q := fun i hi => by
            have hv := congrArg Fin.val hi; simp [firstEmb_apply, e, finCongr] at hv; omega
          exact hA (e q) hnot
        · have hge : n ≤ q.1 := by
            by_contra hlt; push Not at hlt
            exact hq ⟨q.1, hlt⟩ (Fin.ext (by rw [firstEmb_apply]; rfl))
          have hnot : ∀ i : Fin n, firstEmb n (a₁ + a₂) i ≠ e (firstEmb (n + a₁) a₂ q) :=
            fun i hi => by
              have hv := congrArg Fin.val hi; simp [firstEmb_apply, e, finCongr] at hv; omega
          exact hA (e (firstEmb (n + a₁) a₂ q)) hnot
      · rintro ⟨hA2, hA1⟩ q hq
        have hge : n ≤ q.1 := by
          by_contra hlt; push Not at hlt
          exact hq ⟨q.1, hlt⟩ (Fin.ext (by rw [firstEmb_apply]; rfl))
        by_cases hlt : q.1 < n + a₁
        · have hnot : ∀ i : Fin n, firstEmb n a₁ i ≠ ⟨q.1, hlt⟩ := fun i hi => by
            have hv := congrArg Fin.val hi; simp [firstEmb_apply] at hv; omega
          have h := hA1 ⟨q.1, hlt⟩ hnot
          have hidx : e (firstEmb (n + a₁) a₂ ⟨q.1, hlt⟩) = q :=
            Fin.ext (by simp [e, finCongr, firstEmb_apply])
          change y (e (firstEmb (n + a₁) a₂ ⟨q.1, hlt⟩)) = false at h
          rwa [hidx] at h
        · have hnot : ∀ i : Fin (n + a₁), firstEmb (n + a₁) a₂ i ≠ e.symm q := fun i hi => by
            have hv := congrArg Fin.val hi; simp [firstEmb_apply, e, finCongr] at hv; omega
          have h := hA2 (e.symm q) hnot
          simpa [Function.comp_apply] using h
    by_cases hA2 : AgreeOff (firstEmb (n + a₁) a₂) (y ∘ e) (fun _ => false)
    · by_cases hA1 : AgreeOff (firstEmb n a₁) ((y ∘ e) ∘ firstEmb (n + a₁) a₂) (fun _ => false)
      · rw [ite_eq_left (hA_iff.mpr ⟨hA2, hA1⟩), ite_eq_left hA2, ite_eq_left hA1]
        exact congrArg φ.ofLp (funext fun i => congrArg y
          (Fin.ext (by simp [e, finCongr, firstEmb_apply])))
      · rw [ite_eq_right (fun h => hA1 (hA_iff.mp h).2), ite_eq_left hA2, ite_eq_right hA1]
    · rw [ite_eq_right (fun h => hA2 (hA_iff.mp h).1), ite_eq_right hA2]
  have hMap (φ : Qubits ((n + a₁) + a₂)) :
      (D.mapWires e.toEmbedding).eval (reindexQubits e φ) = reindexQubits e (D.eval φ) := by
    ext y
    rw [LayeredCircuit.eval_eq_unitaryEquiv, unitaryEquiv_apply, mulVec, dotProduct,
      reindexQubits_apply, LayeredCircuit.eval_eq_unitaryEquiv, unitaryEquiv_apply, mulVec,
      dotProduct]
    refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun x => ?_
    change ((D.mapWires e.toEmbedding).matrix : Matrix _ _ ℂ) y x * (reindexQubits e φ).ofLp x =
      (D.matrix : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) * φ.ofLp (x ∘ e)
    have hA : AgreeOff e.toEmbedding y x := fun q hq => absurd (hq (e.symm q)) (by simp)
    rw [LayeredCircuit.matrix_mapWires, ite_eq_left hA, reindexQubits_apply]
    rfl
  rw [hAssoc ψ, hMap, (exactImplements_iff.mp hD) (embedZero (a := a₁) ψ),
    ← LayeredCircuit.eval_eq_unitaryEquiv, hAssoc (unitaryEquiv U ψ), ← map_sub,
    (reindexQubits e).norm_map]
  have hsub : embedZero (a := a₂) (C.eval (embedZero (a := a₁) ψ)) -
      embedZero (a := a₂) (embedZero (a := a₁) (unitaryEquiv U ψ)) =
      embedZero (a := a₂) (C.eval (embedZero (a := a₁) ψ) -
        embedZero (a := a₁) (unitaryEquiv U ψ)) := by
    simp only [embedZero_eq_embedState, map_sub]
  rw [hsub, norm_embedZero]
  exact hC ψ

/-- Exact specialization of `approxImplements_comp_exact` (`ε = 0`). -/
theorem exactImplements_comp_exact {n a₁ a₂ : ℕ} {U : Gate n}
    {C : LayeredCircuit (n + a₁)} {D : LayeredCircuit ((n + a₁) + a₂)}
    (hC : ExactImplements U C) (hD : ExactImplements C.matrix D) :
    let e : Fin ((n + a₁) + a₂) ≃ Fin (n + (a₁ + a₂)) := finCongr (add_assoc n a₁ a₂)
    ExactImplements U (D.mapWires e.toEmbedding) := by
  intro e
  have h := approxImplements_comp_exact (hC.toApprox le_rfl) hD
  exact exactImplements_iff.mpr fun ψ =>
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using (approxImplements_iff.mp h) ψ))

/-- `qacGates` supports exact `Th_{9, 5}` (via constant-size exact synthesis over `HasCNOT`). -/
theorem hasMaj9_qacGates : HasMaj9 qacGates := by
  obtain ⟨_, _, h10⟩ := exists_exact_of_hasCNOT hasCNOT_qacGates (k := 10) (by decide)
  obtain ⟨C, _, _, ho, hm⟩ := h10 (thresholdGate 9 5)
  refine hasMaj9_iff.mpr ⟨0, C, ho, exactImplements_iff.mpr fun ψ => ?_⟩
  rw [LayeredCircuit.eval_eq_unitaryEquiv, hm, embedZero_zero, embedZero_zero]

/-! ### Theorem 1 (`thm:intro_main`) and Corollary `BQTC^0 =
  BQNC^0_{wf}` (`main.tex:93-96, 400-411`) -/

/-- **Poly-size constant-depth `QTC^0` approximate Fanout construction**
(`thm:intro_main` / Corollary `main.tex:400-411`): for fixed constants `dMax, Cs, ks1, ks2, Ca,
ka1, ka2`, for every `n ≥ 1` and `prec : ℕ`, there is a `qtcGates` circuit `C` of depth `≤ dMax`,
size and ancillas polynomially bounded in `n + 1` and `prec + 1`, implementing `fanoutGate n` to
operator-norm error `≤ 1 / (prec + 1)`. -/
theorem exists_poly_approx_fanout_qtc :
    ∃ (dMax Cs ks1 ks2 Ca ka1 ka2 : ℕ),
      ∀ (n : ℕ) (_hn : 1 ≤ n) (prec : ℕ),
        ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
          a ≤ Ca * (n + 1) ^ ka1 * (prec + 1) ^ ka2 ∧
          C.depth ≤ dMax ∧
          C.size ≤ Cs * (n + 1) ^ ks1 * (prec + 1) ^ ks2 ∧
          C.IsOver qtcGates ∧
          ApproxImplements (fanoutGate n) C (1 / ((prec : ℝ) + 1)) := by
  obtain ⟨dM1, sM1, hsim1⟩ := exact_sim_qacExactWeight_over_qtc
  let C_N : ℕ := 166259
  refine ⟨19 * dM1, 19 * sM1 * C_N ^ 2, 2, 8, 22 * C_N ^ 3, 3, 12,
    fun n hn prec => ?_⟩
  let K : ℕ := max n (max 128 (83000 * (prec + 1) ^ 4))
  let N : ℕ := 2 * K
  have hN_pos : 0 < N := by dsimp only [N, K]; omega
  have hn_le_N : n ≤ N := by dsimp only [N, K]; omega
  have hK_lt_N : K < N := by dsimp only [N, K]; omega
  let S : Finset (Fin N → Bool) := exactWeightSet N K
  have hS_par : IsParityRestricted S := isParityRestricted_exactWeightSet N K
  have hS_card : S.card = K.centralBinom := by rw [card_exactWeightSet]; rfl
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; exact Nat.centralBinom_pos K)
  have hub := Nat.centralBinom_mul_sqrt_le_four_pow K
  have h4K : (4 : ℝ) ^ K = (2 ^ N : ℝ) := by dsimp only [N]; rw [pow_mul]; norm_num
  have h16 : 16 * S.card ≤ 2 ^ N := by
    have hK128 : 128 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hsq : (16 : ℝ) ≤ Real.sqrt (2 * K + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (128 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK128
      linarith
    have hreal : (16 : ℝ) * (S.card : ℝ) ≤ (2 ^ N : ℝ) := by
      have h1 : (S.card : ℝ) * 16 ≤ (S.card : ℝ) * Real.sqrt (2 * K + 1) :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      rw [hS_card] at h1 ⊢
      rw [← h4K]; linarith
    exact_mod_cast hreal
  -- Step 1: Grid circuit on `N + N * m` qubits over `qacParityRestrictedGates S`
  let m := gridColumns N S.card
  obtain ⟨hdG, hsG, hm_bound, hoG, hnekN⟩ := theorem_grid hN_pos hS_par hS_ne h16
  have hm_poly : m ≤ (N + 1) ^ 2 := by
    have hlb : 2 ^ N ≤ (N + 1) * S.card := by
      rw [hS_card]; dsimp only [N]
      have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom K
      rwa [show 4 ^ K = 2 ^ (2 * K) by rw [pow_mul]; norm_num] at h
    have hsq_lb : 2 ^ (2 * N) ≤ (N + 1) ^ 2 * S.card ^ 2 := by
      rw [mul_comm 2 N, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hlb 2
    have hS_pos : 0 < S.card ^ 2 := by have := Finset.card_pos.mpr hS_ne; positivity
    have hle : 16 * S.card ^ 2 * m ≤ (N + 1) ^ 2 * S.card ^ 2 := hm_bound.trans hsq_lb
    exact Nat.le_of_mul_le_mul_right (by nlinarith) hS_pos
  -- Step 2: Reindex `gridCircuit` to `n + ((N - n) + N * m)` qubits
  let G := gridCircuit hN_pos S m
  let M : ℕ := (N - n) + N * m
  let eG : Fin (N + N * m) ≃ Fin (n + M) := finCongr (by dsimp [M]; omega)
  let Gn : LayeredCircuit (n + M) := G.mapWires eG.toEmbedding
  have hoGn : Gn.IsOver (qacParityRestrictedGates S) := LayeredCircuit.isOver_mapWires _ hoG
  have hNek_n_raw : IsApproxNekomata n M (8 * (S.card : ℝ) / (2 ^ N : ℝ))
      (Gn.eval (ket fun _ => false)) := by
    rw [show Gn.eval (ket fun _ => false) = reindexQubits eG (G.eval (ket fun _ => false)) from
      eval_mapWires_equiv_zero eG G]
    exact isApproxNekomata_of_le hn_le_N hnekN
  -- Error bound: `8 * |S| / 2^N ≤ (1 / (6 * (prec + 1)))^2`
  let ε : ℝ := 1 / (6 * ((prec : ℝ) + 1))
  have hε0 : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (prec : ℝ) := Nat.cast_nonneg prec
    linarith
  have herr_le : 8 * (S.card : ℝ) / (2 ^ N : ℝ) ≤ ε ^ 2 := by
    have hK_ge : (83000 : ℝ) * ((prec : ℝ) + 1) ^ 4 ≤ (K : ℝ) := by
      have : 83000 * (prec + 1) ^ 4 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      exact_mod_cast this
    have hsqrt_ge : 288 * ((prec : ℝ) + 1) ^ 2 ≤ Real.sqrt (2 * (K : ℝ) + 1) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h1 : (288 * ((prec : ℝ) + 1) ^ 2) ^ 2 = 82944 * ((prec : ℝ) + 1) ^ 4 := by ring
      linarith
    have hr_le : (S.card : ℝ) / (2 ^ N : ℝ) ≤ 1 / Real.sqrt (2 * (K : ℝ) + 1) := by
      rw [hS_card, ← h4K, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hub
    have hinv_le : 1 / Real.sqrt (2 * (K : ℝ) + 1) ≤ 1 / (288 * ((prec : ℝ) + 1) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hsqrt_ge
    have h8 : 8 * ((S.card : ℝ) / (2 ^ N : ℝ)) ≤ 8 * (1 / (288 * ((prec : ℝ) + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hr_le.trans hinv_le) (by norm_num)
    have hrew1 : 8 * (S.card : ℝ) / (2 ^ N : ℝ) = 8 * ((S.card : ℝ) / (2 ^ N : ℝ)) := by ring
    have hrew2 : 8 * (1 / (288 * ((prec : ℝ) + 1) ^ 2)) = ε ^ 2 := by
      dsimp only [ε]; field_simp [show ((prec : ℝ) + 1) ≠ 0 by positivity]; ring
    linarith
  have hNek_n : IsApproxNekomata n M (ε ^ 2) (Gn.eval (ket fun _ => false)) :=
    isApproxNekomata_mono herr_le hNek_n_raw
  -- Step 3: Nekomata → Parity → Fanout over `qacParityRestrictedGates S`
  obtain ⟨hN2P, _, _⟩ := lemma_approx_nek_par_fan_sqrt_fidelity
    (starClosed_qacParityRestrictedGates S) (qacGates_subset_qacParityRestrictedGates S)
    n (by omega) hε0 hε1
  have hprec0 : (0 : ℝ) ≤ 1 / ((prec : ℝ) + 1) := by positivity
  have hprec1 : (1 : ℝ) / ((prec : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ (prec : ℝ) := Nat.cast_nonneg prec; linarith
  obtain ⟨_, hP2F, _⟩ := lemma_approx_nek_par_fan_sqrt_fidelity
    (starClosed_qacParityRestrictedGates S) (qacGates_subset_qacParityRestrictedGates S)
    n (by omega) hprec0 hprec1
  obtain ⟨Pcirc, hdP, hsP, hoP, hapP⟩ := hN2P hoGn hNek_n
  have h6ε : 6 * ε = 1 / ((prec : ℝ) + 1) := by
    dsimp only [ε]; field_simp [show ((prec : ℝ) + 1) ≠ 0 by positivity]
  rw [h6ε] at hapP
  obtain ⟨Fcirc, hdF, hsF, hoF, hapF⟩ := hP2F hoP hapP
  -- Step 4: Simulate `Fcirc` over `qtcGates` via `exact_sim_qacExactWeight_over_qtc`
  obtain ⟨a1, Fqtc, ha1, hdFq, hsFq, hoFq, hExFq⟩ := hsim1 hK_lt_N Fcirc hoF
  let eF : Fin (((n + 1) + (n + M)) + a1) ≃ Fin ((n + 1) + ((n + M) + a1)) :=
    finCongr (add_assoc (n + 1) (n + M) a1)
  -- Step 5: Verify polynomial resource bounds
  have hN1_le : N + 1 ≤ C_N * (n + 1) * (prec + 1) ^ 4 := by
    have hK_le : K ≤ n + 128 + 83000 * (prec + 1) ^ 4 :=
      max_le (Nat.le_trans (Nat.le_add_right n 128) (Nat.le_add_right _ _))
        (max_le (Nat.le_trans (Nat.le_add_left 128 n) (Nat.le_add_right _ _))
          (Nat.le_add_left _ _))
    have hp1 : 1 ≤ (prec + 1) ^ 4 := Nat.one_le_pow 4 _ (Nat.succ_pos _)
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : n + 128 ≤ 129 * (n + 1) := by omega
    have hterm1 : n + 128 ≤ 129 * (n + 1) * (prec + 1) ^ 4 :=
      h1.trans (Nat.le_mul_of_pos_right _ hp1)
    have hterm2 : 83000 * (prec + 1) ^ 4 ≤ 83000 * (n + 1) * (prec + 1) ^ 4 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn1)
    have hsum : K ≤ 83129 * (n + 1) * (prec + 1) ^ 4 :=
      calc
        K ≤ (n + 128) + 83000 * (prec + 1) ^ 4 := hK_le
        _ ≤ 129 * (n + 1) * (prec + 1) ^ 4 + 83000 * (n + 1) * (prec + 1) ^ 4 :=
            Nat.add_le_add hterm1 hterm2
        _ = 83129 * (n + 1) * (prec + 1) ^ 4 := by ring
    have hprod1 : 1 ≤ (n + 1) * (prec + 1) ^ 4 := Nat.mul_pos hn1 hp1
    calc
      N + 1 = 2 * K + 1 := rfl
      _ ≤ 2 * (83129 * (n + 1) * (prec + 1) ^ 4) + (n + 1) * (prec + 1) ^ 4 :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hsum) hprod1
      _ = C_N * (n + 1) * (prec + 1) ^ 4 := by dsimp only [C_N]; ring
  have hN_sq : N ≤ (N + 1) ^ 2 := by
    calc
      N ≤ N + 1 := Nat.le_succ N
      _ = (N + 1) * 1 := (mul_one _).symm
      _ ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos N)
      _ = (N + 1) ^ 2 := (pow_two _).symm
  have hGsize : G.size ≤ 4 * (N + 1) ^ 2 :=
    calc
      G.size ≤ N + 3 * m := hsG
      _ ≤ (N + 1) ^ 2 + 3 * (N + 1) ^ 2 := Nat.add_le_add hN_sq (Nat.mul_le_mul_left 3 hm_poly)
      _ = 4 * (N + 1) ^ 2 := by ring
  have hFsize : Fcirc.size ≤ 19 * (N + 1) ^ 2 := by
    have hsGn : Gn.size = G.size := LayeredCircuit.size_mapWires _ _
    have h2n : 2 * n + 1 ≤ 3 * (N + 1) ^ 2 := by
      have h1 : 2 * n + 1 ≤ 3 * (N + 1) := by omega
      have h2 : N + 1 ≤ (N + 1) ^ 2 := by
        calc
          N + 1 = (N + 1) * 1 := (mul_one _).symm
          _ ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos N)
          _ = (N + 1) ^ 2 := (pow_two _).symm
      exact h1.trans (Nat.mul_le_mul_left 3 h2)
    calc
      Fcirc.size = 4 * Gn.size + 2 * n + 1 := by omega
      _ = 4 * G.size + (2 * n + 1) := by rw [hsGn]; ring
      _ ≤ 4 * (4 * (N + 1) ^ 2) + 3 * (N + 1) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 hGsize) h2n
      _ = 19 * (N + 1) ^ 2 := by ring
  refine ⟨(n + M) + a1, Fqtc.mapWires eF.toEmbedding, ?_, ?_, ?_,
    LayeredCircuit.isOver_mapWires _ hoFq, approxImplements_comp_exact hapF hExFq⟩
  · -- Ancilla bound: `(n + M) + a1 ≤ 22 * (N + 1)^3`
    have hanc1 : (n + M) + a1 ≤ 22 * (N + 1) ^ 3 := by
      have h1 : n + M = N + N * m := by dsimp only [M]; omega
      have h2 : N * m ≤ (N + 1) ^ 3 := by
        calc
          N * m ≤ (N + 1) * (N + 1) ^ 2 := Nat.mul_le_mul (Nat.le_succ N) hm_poly
          _ = (N + 1) ^ 3 := by ring
      have h3 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos N) (by decide)
      have h4 : N ≤ (N + 1) ^ 3 := hN_sq.trans h3
      have h5 : a1 ≤ 19 * (N + 1) ^ 3 := ha1.trans (hFsize.trans (Nat.mul_le_mul_left 19 h3))
      calc
        (n + M) + a1 = (N + N * m) + a1 := by rw [h1]
        _ ≤ ((N + 1) ^ 3 + (N + 1) ^ 3) + 19 * (N + 1) ^ 3 :=
            Nat.add_le_add (Nat.add_le_add h4 h2) h5
        _ ≤ 22 * (N + 1) ^ 3 := by
            have : ((N + 1) ^ 3 + (N + 1) ^ 3) + 19 * (N + 1) ^ 3 = 21 * (N + 1) ^ 3 := by ring
            rw [this]; exact Nat.mul_le_mul_right _ (by decide)
    calc
      (n + M) + a1 ≤ 22 * (N + 1) ^ 3 := hanc1
      _ ≤ 22 * (C_N * (n + 1) * (prec + 1) ^ 4) ^ 3 :=
          Nat.mul_le_mul_left 22 (Nat.pow_le_pow_left hN1_le 3)
      _ = 22 * C_N ^ 3 * (n + 1) ^ 3 * (prec + 1) ^ 12 := by ring
  · -- Depth bound: `≤ 19 * dM1`
    rw [LayeredCircuit.depth_mapWires]
    have hdGn : Gn.depth ≤ 4 := by dsimp only [Gn]; rw [LayeredCircuit.depth_mapWires]; exact hdG
    have hdF19 : Fcirc.depth ≤ 19 := by omega
    calc
      Fqtc.depth ≤ dM1 * Fcirc.depth := hdFq
      _ ≤ dM1 * 19 := Nat.mul_le_mul_left dM1 hdF19
      _ = 19 * dM1 := mul_comm _ _
  · -- Size bound: `≤ 19 * sM1 * (N + 1)^2`
    rw [LayeredCircuit.size_mapWires]
    have hsz1 : Fqtc.size ≤ 19 * sM1 * (N + 1) ^ 2 := by
      calc
        Fqtc.size ≤ sM1 * Fcirc.size := hsFq
        _ ≤ sM1 * (19 * (N + 1) ^ 2) := Nat.mul_le_mul_left sM1 hFsize
        _ = 19 * sM1 * (N + 1) ^ 2 := by ring
    calc
      Fqtc.size ≤ 19 * sM1 * (N + 1) ^ 2 := hsz1
      _ ≤ 19 * sM1 * (C_N * (n + 1) * (prec + 1) ^ 4) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN1_le 2)
      _ = 19 * sM1 * C_N ^ 2 * (n + 1) ^ 2 * (prec + 1) ^ 8 := by ring

/-- **Corollary (`main.tex:400-411`)**: `BQTC^0 = BQNC^0_{wf}`. -/
theorem bqtc_zero_eq_bqncWf_zero : BQTC 0 = BQNCwf 0 := by
  refine Set.Subset.antisymm (bqtc_subset_bqncWf 0) ?_
  obtain ⟨dF, CsF, ks1F, ks2F, CaF, ka1F, ka2F, hFan⟩ := exists_poly_approx_fanout_qtc
  obtain ⟨d2, s2, h2⟩ := exists_exact_of_hasCNOT hasCNOT_qtcGates (k := 2) (by norm_num)
  refine boundedErrorClass_subset_of_approx_gate_sim hasCNOT_qtcGates hasMaj9_qtcGates
    (max d2 dF) (max 1 (max s2 CsF)) (max 1 ks1F) ks2F (max 1 CaF) ka1F ka2F
    (fun {k} U hU prec => ?_) 0
  rcases hU with hqnc | ⟨r, hr⟩
  · rcases mem_qncGates_iff.mp hqnc with hk1 | hk2
    · subst hk1
      refine ⟨0, LayeredCircuit.singleQubitGate U 0, by positivity, by simp, by simp,
        LayeredCircuit.isOver_singleQubitGate _ _ _, approxImplements_iff.mpr fun ψ => ?_⟩
      have hM : (LayeredCircuit.singleQubitGate U 0).matrix = U := by
        apply Subtype.ext; ext a b; rw [singleQubitGate_matrix]
        rw [ite_eq_left (fun j hj => absurd (Subsingleton.elim j 0) hj)]
        have ha : (fun _ : Fin 1 => a 0) = a := funext fun i => congrArg a (Subsingleton.elim 0 i)
        have hb : (fun _ : Fin 1 => b 0) = b := funext fun i => congrArg b (Subsingleton.elim 0 i)
        rw [ha, hb]
      rw [LayeredCircuit.eval_eq_unitaryEquiv, hM, embedZero_zero, embedZero_zero, sub_self,
        norm_zero]
      positivity
    · subst hk2
      obtain ⟨D, hd, hs, ho, hm⟩ := h2 U
      refine ⟨0, D, by positivity, hd.trans (le_max_left _ _), ?_, ho,
        approxImplements_iff.mpr fun ψ => ?_⟩
      · have hs1 : s2 ≤ max 1 (max s2 CsF) := (le_max_left _ _).trans (le_max_right _ _)
        have hpow1 : 1 ≤ (2 + 1) ^ max 1 ks1F := Nat.one_le_pow _ _ (by omega)
        have hpow2 : 1 ≤ (prec + 1) ^ ks2F := Nat.one_le_pow _ _ (by omega)
        calc
          D.size ≤ s2 * 1 * 1 := by omega
          _ ≤ max 1 (max s2 CsF) * (2 + 1) ^ max 1 ks1F * (prec + 1) ^ ks2F :=
              Nat.mul_le_mul (Nat.mul_le_mul hs1 hpow1) hpow2
      · rw [LayeredCircuit.eval_eq_unitaryEquiv, hm, embedZero_zero, embedZero_zero, sub_self,
          norm_zero]
        positivity
  · cases hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, LayeredCircuit.empty 1, by positivity, by simp, by simp,
        LayeredCircuit.isOver_empty _ _, approxImplements_iff.mpr fun ψ => ?_⟩
      have hfan0 : fanoutGate 0 = 1 := by
        apply Subtype.ext; ext a b
        rw [fanoutGate_apply, Submonoid.coe_one, Matrix.one_apply]
        have hb : (fun i : Fin (0 + 1) => if i = 0 then b 0 else b i ^^ b 0) = b :=
          funext fun i => by have hi : i = 0 := Fin.ext (by omega); simp [hi]
        rw [hb]
      rw [embedZero_zero, LayeredCircuit.eval_empty, hfan0, unitaryEquiv_one, embedZero_zero,
        sub_self, norm_zero]
      positivity
    · obtain ⟨a, C, ha, hd, hs, ho, hap⟩ := hFan r (by omega) prec
      refine ⟨a, C, ?_, hd.trans (le_max_right _ _), ?_, ho, hap⟩
      · calc
          a ≤ CaF * (r + 1) ^ ka1F * (prec + 1) ^ ka2F := ha
          _ ≤ max 1 CaF * ((r + 1) + 1) ^ ka1F * (prec + 1) ^ ka2F := by
            gcongr
            · exact le_max_right _ _
            · omega
      · calc
          C.size ≤ CsF * (r + 1) ^ ks1F * (prec + 1) ^ ks2F := hs
          _ ≤ max 1 (max s2 CsF) * ((r + 1) + 1) ^ max 1 ks1F * (prec + 1) ^ ks2F := by
            refine Nat.mul_le_mul (Nat.mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) ?_)
              le_rfl
            calc
              (r + 1) ^ ks1F ≤ (r + 1) ^ max 1 ks1F :=
                Nat.pow_le_pow_right (Nat.succ_pos r) (le_max_right _ _)
              _ ≤ ((r + 1) + 1) ^ max 1 ks1F := Nat.pow_le_pow_left (Nat.le_succ _) _

/-- **Theorem 1 (`thm:intro_main`, `main.tex:93-96`)**: poly-size constant-depth `QTC^0` circuits
compute Fanout to arbitrary `1 / poly` precision, and `BQTC^0 = BQNC^0_{wf}`. -/
theorem theorem_intro_main :
    (∃ (dMax Cs ks1 ks2 Ca ka1 ka2 : ℕ),
      ∀ (n : ℕ) (_hn : 1 ≤ n) (prec : ℕ),
        ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
          a ≤ Ca * (n + 1) ^ ka1 * (prec + 1) ^ ka2 ∧
          C.depth ≤ dMax ∧
          C.size ≤ Cs * (n + 1) ^ ks1 * (prec + 1) ^ ks2 ∧
          C.IsOver qtcGates ∧
          ApproxImplements (fanoutGate n) C (1 / ((prec : ℝ) + 1))) ∧
    BQTC 0 = BQNCwf 0 :=
  ⟨exists_poly_approx_fanout_qtc, bqtc_zero_eq_bqncWf_zero⟩

/-! ### Theorem 2 (`thm:intro_general`, `main.tex:105-108`) -/

/-- **General bootstrapping over `QAC_{{S_m}}` (`thm:intro_general`, `main.tex:105-108`)**:
given any family `{S_m}` of parity-restricted subsets with
`c₁ * 2^m / (m + 1)^{d₁} ≤ |S_m| ≤ c₂ * 2^m / (m + 1)^{d₂}` (`c₁, c₂ > 0`, `1 ≤ d₂`, `m ≥ m₀`),
there exist constant-depth (`≤ 19`) polynomial-size `QAC_{{S_m}}` circuits approximating
`fanoutGate n` to arbitrary `1 / (prec + 1)` operator-norm error. -/
theorem exists_poly_approx_fanout_qacFamily (S : ∀ m, Finset (Fin m → Bool))
    (hPar : ∀ m, IsParityRestricted (S m))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {d₁ d₂ m₀ : ℕ} (hd₂ : 1 ≤ d₂)
    (hBounds : ∀ m, m₀ ≤ m →
      c₁ * (2 ^ m : ℝ) / ((m : ℝ) + 1) ^ d₁ ≤ ((S m).card : ℝ) ∧
      ((S m).card : ℝ) ≤ c₂ * (2 ^ m : ℝ) / ((m : ℝ) + 1) ^ d₂) :
    ∃ (Cs ks1 ks2 Ca ka1 ka2 : ℕ),
      ∀ (n : ℕ) (_hn : 1 ≤ n) (prec : ℕ),
        ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
          a ≤ Ca * (n + 1) ^ ka1 * (prec + 1) ^ ka2 ∧
          C.depth ≤ 19 ∧
          C.size ≤ Cs * (n + 1) ^ ks1 * (prec + 1) ^ ks2 ∧
          C.IsOver (qacParityFamilyGates S) ∧
          ApproxImplements (fanoutGate n) C (1 / ((prec : ℝ) + 1)) := by
  let Cinv : ℕ := Nat.ceil (1 / c₁) ^ 2 + 1
  let Cstep : ℕ := m₀ + 2 + Nat.ceil (16 * c₂) + Nat.ceil (288 * c₂)
  let B := qacParityFamilyGates S
  refine ⟨(16 * Cinv + 3) * Cstep ^ (2 * d₁ + 1), 2 * d₁ + 1, 2 * (2 * d₁ + 1),
    (2 * Cinv + 1) * Cstep ^ (2 * d₁ + 1), 2 * d₁ + 1, 2 * (2 * d₁ + 1), fun n hn prec => ?_⟩
  let N : ℕ := max (max n m₀)
    (max 1 (max (Nat.ceil (16 * c₂)) (Nat.ceil (288 * c₂ * ((prec : ℝ) + 1) ^ 2))))
  have hN_pos : 0 < N := by dsimp only [N]; omega
  have hn_le_N : n ≤ N := (le_max_left n m₀).trans (le_max_left _ _)
  have hm0_le_N : m₀ ≤ N := (le_max_right n m₀).trans (le_max_left _ _)
  obtain ⟨hS_lb, hS_ub⟩ := hBounds N hm0_le_N
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
  have hpow_d2 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ d₂ := by
    calc
      (N : ℝ) + 1 = ((N : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((N : ℝ) + 1) ^ d₂ := pow_le_pow_right₀ hN1_ge1 hd₂
  have hS_ub1 : ((S N).card : ℝ) / (2 ^ N : ℝ) ≤ c₂ / ((N : ℝ) + 1) := by
    have h1 : ((S N).card : ℝ) / (2 ^ N : ℝ) ≤ c₂ / ((N : ℝ) + 1) ^ d₂ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hS_ub
      linarith
    exact h1.trans (div_le_div_of_nonneg_left hc₂.le (by positivity) hpow_d2)
  have hS_ne : (S N).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hcard0 : ((S N).card : ℝ) = 0 := by simp [h0]
    have hpos : 0 < c₁ * (2 ^ N : ℝ) / ((N : ℝ) + 1) ^ d₁ := by positivity
    linarith
  have h16 : 16 * (S N).card ≤ 2 ^ N := by
    have hN_ge : 16 * c₂ ≤ (N : ℝ) := by
      have hceil : Nat.ceil (16 * c₂) ≤ N :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hreal : (16 : ℝ) * ((S N).card : ℝ) ≤ (2 ^ N : ℝ) := by
      have h1 : 16 * (((S N).card : ℝ) / (2 ^ N : ℝ)) ≤ 16 * (c₂ / ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hS_ub1 (by norm_num)
      have h2 : 16 * (c₂ / ((N : ℝ) + 1)) ≤ 1 := by
        rw [show 16 * (c₂ / ((N : ℝ) + 1)) = (16 * c₂) / ((N : ℝ) + 1) by ring,
          div_le_one (by positivity)]
        linarith
      have h3 : (16 * ((S N).card : ℝ)) / (2 ^ N : ℝ) ≤ 1 := by
        simpa [mul_div_assoc] using h1.trans h2
      rwa [div_le_one (by positivity)] at h3
    exact_mod_cast hreal
  -- Step 1: Grid circuit on `N + N * m` qubits over `qacParityFamilyGates S`
  let m := gridColumns N (S N).card
  obtain ⟨hdG, hsG, hm_bound, hoG, hnekN⟩ := theorem_grid hN_pos (hPar N) hS_ne h16
  have hm_poly : m ≤ Cinv * (N + 1) ^ (2 * d₁) := by
    have hreal : (m : ℝ) ≤ (Cinv : ℝ) * ((N : ℝ) + 1) ^ (2 * d₁) := by
      have h1 : (16 : ℝ) * ((S N).card : ℝ) ^ 2 * (m : ℝ) ≤ (2 ^ (2 * N) : ℝ) := by
        exact_mod_cast hm_bound
      have h2 : c₁ * (2 ^ N : ℝ) ≤ ((S N).card : ℝ) * ((N : ℝ) + 1) ^ d₁ := by
        rwa [div_le_iff₀ (by positivity)] at hS_lb
      have hsq : (c₁ * (2 ^ N : ℝ)) ^ 2 ≤ (((S N).card : ℝ) * ((N : ℝ) + 1) ^ d₁) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      have h2N : (2 ^ (2 * N) : ℝ) = ((2 ^ N : ℝ)) ^ 2 := by
        rw [mul_comm 2 N, pow_mul]
      have hSpos : (0 : ℝ) < ((S N).card : ℝ) ^ 2 := by
        have : 0 < (S N).card := Finset.card_pos.mpr hS_ne; positivity
      have hm_le_sq : (m : ℝ) ≤ (1 / c₁) ^ 2 * ((N : ℝ) + 1) ^ (2 * d₁) := by
        have hc2 : (0 : ℝ) < c₁ ^ 2 := by positivity
        have hmul : (m : ℝ) * (c₁ ^ 2 * ((S N).card : ℝ) ^ 2) ≤
            ((S N).card : ℝ) ^ 2 * ((N : ℝ) + 1) ^ (2 * d₁) := by
          have hpow2 : (((N : ℝ) + 1) ^ d₁) ^ 2 = ((N : ℝ) + 1) ^ (2 * d₁) := by
            rw [← pow_mul, mul_comm]
          have h1' : (m : ℝ) * ((S N).card : ℝ) ^ 2 ≤ (2 ^ N : ℝ) ^ 2 := by nlinarith
          have h3 : (m : ℝ) * (c₁ ^ 2 * ((S N).card : ℝ) ^ 2) =
              c₁ ^ 2 * ((m : ℝ) * ((S N).card : ℝ) ^ 2) := by ring
          have h4 : c₁ ^ 2 * (2 ^ N : ℝ) ^ 2 ≤
              ((S N).card : ℝ) ^ 2 * ((N : ℝ) + 1) ^ (2 * d₁) := by
            nlinarith [hsq, hpow2]
          nlinarith
        have hdiv : (m : ℝ) * c₁ ^ 2 ≤ ((N : ℝ) + 1) ^ (2 * d₁) := by
          nlinarith
        have hrew : (1 / c₁) ^ 2 * ((N : ℝ) + 1) ^ (2 * d₁) =
            ((N : ℝ) + 1) ^ (2 * d₁) / c₁ ^ 2 := by ring
        rw [hrew, le_div_iff₀ hc2]
        exact hdiv
      have hcinv : (1 / c₁) ^ 2 ≤ (Cinv : ℝ) := by
        have h1 : 1 / c₁ ≤ (Nat.ceil (1 / c₁) : ℝ) := Nat.le_ceil _
        have h2 : (1 / c₁) ^ 2 ≤ (Nat.ceil (1 / c₁) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        dsimp only [Cinv]; push_cast; linarith
      exact hm_le_sq.trans (mul_le_mul_of_nonneg_right hcinv (by positivity))
    have hreal' : (m : ℝ) ≤ ((Cinv * (N + 1) ^ (2 * d₁) : ℕ) : ℝ) := by
      push_cast; exact hreal
    exact_mod_cast hreal'
  -- Step 2: Reindex `gridCircuit` to `n + ((N - n) + N * m)` and apply `lemma_approx_nek_par_fan`
  let M : ℕ := (N - n) + N * m
  let e : Fin (N + N * m) ≃ Fin (n + M) := finCongr (by dsimp [M]; omega)
  let Gn : LayeredCircuit (n + M) := (gridCircuit hN_pos (S N) m).mapWires e.toEmbedding
  have hoGn : Gn.IsOver B := by
    have hsub : qacParityRestrictedGates (S N) ⊆ B := by
      intro g hg
      rcases hg with hqac | (hqnc | hUs)
      · exact Or.inl hqac
      · exact Or.inr (Or.inl hqnc)
      · exact Or.inr (Or.inr ⟨N, hUs⟩)
    exact (LayeredCircuit.isOver_mapWires _ hoG).mono hsub
  let ε : ℝ := 1 / (6 * ((prec : ℝ) + 1))
  have hε0 : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (prec : ℝ) := Nat.cast_nonneg prec; linarith
  have herr_le : 8 * ((S N).card : ℝ) / (2 ^ N : ℝ) ≤ ε ^ 2 := by
    have hN_ge : 288 * c₂ * ((prec : ℝ) + 1) ^ 2 ≤ (N : ℝ) := by
      have hceil : Nat.ceil (288 * c₂ * ((prec : ℝ) + 1) ^ 2) ≤ N :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h1 : 8 * (((S N).card : ℝ) / (2 ^ N : ℝ)) ≤ 8 * (c₂ / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hS_ub1 (by norm_num)
    have h2 : 8 * (c₂ / ((N : ℝ) + 1)) ≤ ε ^ 2 := by
      dsimp only [ε]
      rw [show 8 * (c₂ / ((N : ℝ) + 1)) = (8 * c₂) / ((N : ℝ) + 1) by ring,
        _root_.one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hrew : (6 * ((prec : ℝ) + 1)) ^ 2 = 36 * ((prec : ℝ) + 1) ^ 2 := by ring
      rw [hrew]; nlinarith
    have hrew : 8 * ((S N).card : ℝ) / (2 ^ N : ℝ) = 8 * (((S N).card : ℝ) / (2 ^ N : ℝ)) := by
      ring
    linarith
  have hNek_n : IsApproxNekomata n M (ε ^ 2) (Gn.eval (ket fun _ => false)) := by
    rw [show Gn.eval (ket fun _ => false) =
        reindexQubits e ((gridCircuit hN_pos (S N) m).eval (ket fun _ => false)) from
      eval_mapWires_equiv_zero e _]
    exact isApproxNekomata_mono herr_le (isApproxNekomata_of_le hn_le_N hnekN)
  obtain ⟨hN2P, _, _⟩ := lemma_approx_nek_par_fan_sqrt_fidelity
    (starClosed_qacParityFamilyGates S)
      (qacGates_subset_qacParityFamilyGates S) n (by omega) hε0 hε1
  have hprec0 : (0 : ℝ) ≤ 1 / ((prec : ℝ) + 1) := by positivity
  have hprec1 : (1 : ℝ) / ((prec : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ (prec : ℝ) := Nat.cast_nonneg prec; linarith
  obtain ⟨_, hP2F, _⟩ := lemma_approx_nek_par_fan_sqrt_fidelity
    (starClosed_qacParityFamilyGates S)
      (qacGates_subset_qacParityFamilyGates S) n (by omega) hprec0 hprec1
  obtain ⟨Pcirc, hdP, hsP, hoP, hapP⟩ := hN2P hoGn hNek_n
  have h6ε : 6 * ε = 1 / ((prec : ℝ) + 1) := by
    dsimp only [ε]; field_simp [show ((prec : ℝ) + 1) ≠ 0 by positivity]
  rw [h6ε] at hapP
  obtain ⟨Fcirc, hdF, hsF, hoF, hapF⟩ := hP2F hoP hapP
  -- Polynomial bound on `N + 1`
  have hceil_mul : Nat.ceil (288 * c₂ * ((prec : ℝ) + 1) ^ 2) ≤
      Nat.ceil (288 * c₂) * (prec + 1) ^ 2 := by
    refine Nat.ceil_le.mpr ?_
    have hc : 288 * c₂ ≤ (Nat.ceil (288 * c₂) : ℝ) := Nat.le_ceil _
    have h1 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ ((prec : ℝ) + 1) ^ 2)
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h1
  have hN1_le : N + 1 ≤ Cstep * (n + 1) * (prec + 1) ^ 2 := by
    have hN_le : N ≤ n + m₀ + 1 + Nat.ceil (16 * c₂) + Nat.ceil (288 * c₂) * (prec + 1) ^ 2 := by
      dsimp only [N]; omega
    have hp1 : 1 ≤ (prec + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : n + m₀ + 2 + Nat.ceil (16 * c₂) ≤ (m₀ + 2 + Nat.ceil (16 * c₂)) * (n + 1) := by
      have : n ≤ 1 * n := by omega
      have hmul : (m₀ + 2 + Nat.ceil (16 * c₂)) * (n + 1) =
          (m₀ + 2 + Nat.ceil (16 * c₂)) * n + (m₀ + 2 + Nat.ceil (16 * c₂)) := by ring
      have hge : 1 ≤ m₀ + 2 + Nat.ceil (16 * c₂) := by omega
      have hgn : n ≤ (m₀ + 2 + Nat.ceil (16 * c₂)) * n := Nat.le_mul_of_pos_left n hge
      omega
    have hterm1 : n + m₀ + 2 + Nat.ceil (16 * c₂) ≤
        (m₀ + 2 + Nat.ceil (16 * c₂)) * (n + 1) * (prec + 1) ^ 2 :=
      h1.trans (Nat.le_mul_of_pos_right _ hp1)
    have hterm2 : Nat.ceil (288 * c₂) * (prec + 1) ^ 2 ≤
        Nat.ceil (288 * c₂) * (n + 1) * (prec + 1) ^ 2 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn1)
    calc
      N + 1 ≤ (n + m₀ + 2 + Nat.ceil (16 * c₂)) + Nat.ceil (288 * c₂) * (prec + 1) ^ 2 := by omega
      _ ≤ (m₀ + 2 + Nat.ceil (16 * c₂)) * (n + 1) * (prec + 1) ^ 2 +
            Nat.ceil (288 * c₂) * (n + 1) * (prec + 1) ^ 2 := Nat.add_le_add hterm1 hterm2
      _ = Cstep * (n + 1) * (prec + 1) ^ 2 := by dsimp only [Cstep]; ring
  have hNpow_ge : (N + 1) ^ (2 * d₁) ≤ (N + 1) ^ (2 * d₁ + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.le_succ _)
  have hN_le_pow : N + 1 ≤ (N + 1) ^ (2 * d₁ + 1) := by
    calc
      N + 1 = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ (2 * d₁ + 1) := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  refine ⟨n + M, Fcirc, ?_, ?_, ?_, hoF, hapF⟩
  · have hanc1 : n + M ≤ (2 * Cinv + 1) * (N + 1) ^ (2 * d₁ + 1) := by
      have h1 : n + M = N + N * m := by dsimp only [M]; omega
      have h2 : N * m ≤ Cinv * (N + 1) ^ (2 * d₁ + 1) := by
        calc
          N * m ≤ (N + 1) * (Cinv * (N + 1) ^ (2 * d₁)) :=
            Nat.mul_le_mul (Nat.le_succ N) hm_poly
          _ = Cinv * (N + 1) ^ (2 * d₁ + 1) := by rw [pow_succ]; ring
      have h3 : N ≤ (N + 1) ^ (2 * d₁ + 1) := (Nat.le_succ N).trans hN_le_pow
      calc
        n + M = N + N * m := h1
        _ ≤ (N + 1) ^ (2 * d₁ + 1) + Cinv * (N + 1) ^ (2 * d₁ + 1) := Nat.add_le_add h3 h2
        _ ≤ (2 * Cinv + 1) * (N + 1) ^ (2 * d₁ + 1) := by
            have h2c : Cinv * (N + 1) ^ (2 * d₁ + 1) ≤ (2 * Cinv) * (N + 1) ^ (2 * d₁ + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            calc
              (N + 1) ^ (2 * d₁ + 1) + Cinv * (N + 1) ^ (2 * d₁ + 1)
                  ≤ (N + 1) ^ (2 * d₁ + 1) + (2 * Cinv) * (N + 1) ^ (2 * d₁ + 1) :=
                    Nat.add_le_add_left h2c _
              _ = (2 * Cinv + 1) * (N + 1) ^ (2 * d₁ + 1) := by ring
    calc
      n + M ≤ (2 * Cinv + 1) * (N + 1) ^ (2 * d₁ + 1) := hanc1
      _ ≤ (2 * Cinv + 1) * (Cstep * (n + 1) * (prec + 1) ^ 2) ^ (2 * d₁ + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN1_le _)
      _ = (2 * Cinv + 1) * Cstep ^ (2 * d₁ + 1) * (n + 1) ^ (2 * d₁ + 1) *
            (prec + 1) ^ (2 * (2 * d₁ + 1)) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
  · have hdGn : Gn.depth ≤ 4 := by dsimp only [Gn]; rw [LayeredCircuit.depth_mapWires]; exact hdG
    omega
  · have hsGn : Gn.size ≤ (N + 1) + 3 * Cinv * (N + 1) ^ (2 * d₁) := by
      calc
        Gn.size = (gridCircuit hN_pos (S N) m).size := LayeredCircuit.size_mapWires _ _
        _ ≤ N + 3 * m := hsG
        _ ≤ (N + 1) + 3 * (Cinv * (N + 1) ^ (2 * d₁)) :=
            Nat.add_le_add (Nat.le_succ N) (Nat.mul_le_mul_left 3 hm_poly)
        _ = (N + 1) + 3 * Cinv * (N + 1) ^ (2 * d₁) := by ring
    have hsz1 : Fcirc.size ≤ (16 * Cinv + 3) * (N + 1) ^ (2 * d₁ + 1) := by
      have h1 : 4 * Gn.size + 2 * n + 1 ≤
          4 * ((N + 1) + 3 * Cinv * (N + 1) ^ (2 * d₁)) + 2 * N + 1 := by omega
      have h2 : 4 * (N + 1) + 2 * N + 1 ≤ 7 * (N + 1) := by omega
      have hC1 : 1 ≤ Cinv := by dsimp only [Cinv]; omega
      have h7 : 7 * (N + 1) ≤ (4 * Cinv + 3) * (N + 1) ^ (2 * d₁ + 1) := by
        calc
          7 * (N + 1) ≤ (4 * Cinv + 3) * (N + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (4 * Cinv + 3) * (N + 1) ^ (2 * d₁ + 1) := Nat.mul_le_mul_left _ hN_le_pow
      have h12 : 12 * Cinv * (N + 1) ^ (2 * d₁) ≤ 12 * Cinv * (N + 1) ^ (2 * d₁ + 1) :=
        Nat.mul_le_mul_left _ hNpow_ge
      calc
        Fcirc.size = 4 * Gn.size + 2 * n + 1 := by omega
        _ ≤ 4 * ((N + 1) + 3 * Cinv * (N + 1) ^ (2 * d₁)) + 2 * N + 1 := h1
        _ = (4 * (N + 1) + 2 * N + 1) + 12 * Cinv * (N + 1) ^ (2 * d₁) := by ring
        _ ≤ (4 * Cinv + 3) * (N + 1) ^ (2 * d₁ + 1) + 12 * Cinv * (N + 1) ^ (2 * d₁ + 1) :=
            Nat.add_le_add (h2.trans h7) h12
        _ = (16 * Cinv + 3) * (N + 1) ^ (2 * d₁ + 1) := by ring
    calc
      Fcirc.size ≤ (16 * Cinv + 3) * (N + 1) ^ (2 * d₁ + 1) := hsz1
      _ ≤ (16 * Cinv + 3) * (Cstep * (n + 1) * (prec + 1) ^ 2) ^ (2 * d₁ + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN1_le _)
      _ = (16 * Cinv + 3) * Cstep ^ (2 * d₁ + 1) * (n + 1) ^ (2 * d₁ + 1) *
            (prec + 1) ^ (2 * (2 * d₁ + 1)) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring

/-- **Theorem 2 (`thm:intro_general`, `main.tex:105-108`)**: for any parity-restricted family
`{S_m}` with `|S_m| = Θ(2^m / poly(m))`, poly-size constant-depth `QAC_{{S_m}}` circuits
approximate `Fanout_n` to arbitrary `1 / poly` precision, and hence
`BQNCwf 0 ⊆ BoundedErrorClass (qacParityFamilyGates S) 0`. -/
theorem theorem_intro_general (S : ∀ m, Finset (Fin m → Bool))
    (hPar : ∀ m, IsParityRestricted (S m))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {d₁ d₂ m₀ : ℕ} (hd₂ : 1 ≤ d₂)
    (hBounds : ∀ m, m₀ ≤ m →
      c₁ * (2 ^ m : ℝ) / ((m : ℝ) + 1) ^ d₁ ≤ ((S m).card : ℝ) ∧
      ((S m).card : ℝ) ≤ c₂ * (2 ^ m : ℝ) / ((m : ℝ) + 1) ^ d₂) :
    (∃ (Cs ks1 ks2 Ca ka1 ka2 : ℕ),
      ∀ (n : ℕ) (_hn : 1 ≤ n) (prec : ℕ),
        ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
          a ≤ Ca * (n + 1) ^ ka1 * (prec + 1) ^ ka2 ∧
          C.depth ≤ 19 ∧
          C.size ≤ Cs * (n + 1) ^ ks1 * (prec + 1) ^ ks2 ∧
          C.IsOver (qacParityFamilyGates S) ∧
          ApproxImplements (fanoutGate n) C (1 / ((prec : ℝ) + 1))) ∧
    BQNCwf 0 ⊆ BoundedErrorClass (qacParityFamilyGates S) 0 := by
  have hFan := exists_poly_approx_fanout_qacFamily S hPar hc₁ hc₂ hd₂ hBounds
  refine ⟨hFan, ?_⟩
  obtain ⟨CsF, ks1F, ks2F, CaF, ka1F, ka2F, hF⟩ := hFan
  have hqnc_sub : qncGates ⊆ qacParityFamilyGates S := fun _ h => Or.inr (Or.inl h)
  have hCNOT : HasCNOT (qacParityFamilyGates S) := hasCNOT_of_qncGates_subset hqnc_sub
  have hMaj9 : HasMaj9 (qacParityFamilyGates S) := by
    obtain ⟨a, C, ho, hEx⟩ := hasMaj9_iff.mp hasMaj9_qacGates
    exact hasMaj9_iff.mpr ⟨a, C, ho.mono (qacGates_subset_qacParityFamilyGates S), hEx⟩
  refine boundedErrorClass_subset_of_approx_gate_sim hCNOT hMaj9
    19 (max 1 CsF) (max 1 ks1F) ks2F (max 1 CaF) ka1F ka2F (fun {k} U hU prec => ?_) 0
  rcases hU with hqnc | ⟨r, hr⟩
  · refine ⟨0, LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩, by positivity,
      by simp, ?_, LayeredCircuit.isOver_singleGate (hqnc_sub hqnc),
      approxImplements_iff.mpr fun ψ => ?_⟩
    · simp only [LayeredCircuit.size_singleGate]
      have h1 : 1 ≤ max 1 CsF := le_max_left _ _
      have h2 : 1 ≤ (k + 1) ^ max 1 ks1F := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h3 : 1 ≤ (prec + 1) ^ ks2F := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc
        1 = 1 * 1 * 1 := by ring
        _ ≤ max 1 CsF * (k + 1) ^ max 1 ks1F * (prec + 1) ^ ks2F :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    · have hM : (LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩).matrix = U :=
        matrix_singleGate_refl U
      rw [LayeredCircuit.eval_eq_unitaryEquiv, hM, embedZero_zero, embedZero_zero, sub_self,
        norm_zero]
      positivity
  · cases hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, LayeredCircuit.empty 1, by positivity, by simp, by simp,
        LayeredCircuit.isOver_empty _ _, approxImplements_iff.mpr fun ψ => ?_⟩
      have hfan0 : fanoutGate 0 = 1 := by
        apply Subtype.ext; ext a b
        rw [fanoutGate_apply, Submonoid.coe_one, Matrix.one_apply]
        have hb : (fun i : Fin (0 + 1) => if i = 0 then b 0 else b i ^^ b 0) = b :=
          funext fun i => by have hi : i = 0 := Fin.ext (by omega); simp [hi]
        rw [hb]
      rw [embedZero_zero, LayeredCircuit.eval_empty, hfan0, unitaryEquiv_one, embedZero_zero,
        sub_self, norm_zero]
      positivity
    · obtain ⟨a, C, ha, hd, hs, ho, hap⟩ := hF r (by omega) prec
      refine ⟨a, C, ?_, hd, ?_, ho, hap⟩
      · calc
          a ≤ CaF * (r + 1) ^ ka1F * (prec + 1) ^ ka2F := ha
          _ ≤ max 1 CaF * ((r + 1) + 1) ^ ka1F * (prec + 1) ^ ka2F := by
            gcongr
            · exact le_max_right _ _
            · omega
      · calc
          C.size ≤ CsF * (r + 1) ^ ks1F * (prec + 1) ^ ks2F := hs
          _ ≤ max 1 CsF * ((r + 1) + 1) ^ max 1 ks1F * (prec + 1) ^ ks2F := by
            refine Nat.mul_le_mul (Nat.mul_le_mul (le_max_right _ _) ?_) le_rfl
            calc
              (r + 1) ^ ks1F ≤ (r + 1) ^ max 1 ks1F :=
                Nat.pow_le_pow_right (Nat.succ_pos r) (le_max_right _ _)
              _ ≤ ((r + 1) + 1) ^ max 1 ks1F := Nat.pow_le_pow_left (Nat.le_succ _) _

end Papers.arxiv_2411_04953
