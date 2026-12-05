module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Murthy, Santosh Kumar Upadhyaya,
   Srinivas Vivek, "Ciphertext-Only Attack on a Secure $k$-NN Computation on Cloud",
   arXiv:2403.09080, https://arxiv.org/abs/2403.09080. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_09080/README.md.
-/

public import Papers.arxiv_2403_09080.Scheme
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (Greedy Span-Membership Attack) and Deterministic Analysis

This module formalizes Section 3.2 and Algorithm 1 (`\label{algo1}`, `main.tex:144-255`) of
Shyam Murthy, Santosh Kumar Upadhyaya, and Srinivas Vivek, *Ciphertext-Only Attack on a Secure
$k$-NN Computation on Cloud* (`arXiv:2403.09080`).

## Main definitions

- `Papers.arxiv_2403_09080.GreedySpanState`, `greedySpanStep`, `greedySpanFold`:
  exact streaming subspace-span membership counter maintaining the spanning set `β` and the
  counters `inSpan` and `notInSpan`.
- `Papers.arxiv_2403_09080.ciphertextDiffs`, `encryptMultiDet`:
  multi-message deterministic encryption and consecutive ciphertext differences `c_{i+1} - c_i`.
- `Papers.arxiv_2403_09080.algorithm1State`, `algorithm1`:
  exact formalization of Algorithm 1 (`main.tex:221-255`).
- `Papers.arxiv_2403_09080.zeroMultiMessage`, `canonicalDistinctMultiMsg`:
  the all-zero multi-message `a` (`main.tex:153`) and an explicit pairwise-distinct multi-message
  `b` whose first `d + 1` differences have full rank in the `(d + 1)`-dimensional message block.
- `Papers.arxiv_2403_09080.rankAttack`:
  direct subspace-dimension distinguisher (`finrank > ε`) capturing the core idea of `main.tex:146`
  across all positive dimensions `d ≥ 1, ε ≥ 1` (including `d < ε`).

## Main results

- `Papers.arxiv_2403_09080.greedySpanFold_notInSpan_eq_finrank_sub`:
  exact streaming invariant `notInSpan = finrank(span β_final) - finrank(span β_init)`.
- `Papers.arxiv_2403_09080.algorithm1_eq_false_iff`:
  Algorithm 1 outputs `0` (`false`) iff the rank increases by at most `ε` over steps `ε .. 3ε - 1`.
- `Papers.arxiv_2403_09080.algorithm1_zeroMultiMessage`:
  on the all-zero multi-message `a`, Algorithm 1 outputs `0` (`false`) deterministically for every
  secret key and every nonce sequence (`main.tex:202-208`).
- `Papers.arxiv_2403_09080.algorithm1_canonicalDistinctMultiMsg_of_two_mul_le`:
  whenever `2 * ε ≤ d`, Algorithm 1 outputs `1` (`true`) deterministically on
  `canonicalDistinctMultiMsg` for every secret key and every nonce sequence.
- `Papers.arxiv_2403_09080.algorithm1_eq_false_of_lt`, `algorithm1_lt_counterexample`:
  sharp parameter threshold showing Algorithm 1 outputs `0` on arbitrary messages when `d < ε` and
  the initial `ε` differences are linearly independent.
- `Papers.arxiv_2403_09080.algorithm1_zeroMultiMessage_inSpan_eq_eps_counterexample`:
  witness distinguishing prose `in_span > ε` (`main.tex:199`) from Algorithm 1's `in_span ≥ ε`
  (`main.tex:249`).
-/

public section

namespace Papers.arxiv_2403_09080

open Matrix

/-- State of the greedy span-membership counting loop (`main.tex:194-200`, `231-248`):
current spanning set `basis`, number `inSpan` of vectors already in the span, and number
`notInSpan` of vectors outside the span that were added to `basis`. -/
@[ext]
structure GreedySpanState (V : Type*) where
  /-- Current set `β` of spanning vectors. -/
  basis : Finset V
  /-- Counter `in_span_cnt`. -/
  inSpan : ℕ
  /-- Counter `not_in_span_cnt`. -/
  notInSpan : ℕ

section GreedySpan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Single iteration of the greedy span-membership loop (`main.tex:241-247`): if `v` lies in the
`K`-span of `st.basis`, increment `inSpan`; otherwise add `v` to `st.basis` and increment
`notInSpan`. -/
noncomputable def greedySpanStep (st : GreedySpanState V) (v : V) : GreedySpanState V := by
  classical
  exact if v ∈ Submodule.span K (st.basis : Set V) then
    { st with inSpan := st.inSpan + 1 }
  else
    { basis := insert v st.basis, inSpan := st.inSpan, notInSpan := st.notInSpan + 1 }

/-- Execute the greedy span-membership loop over a list `vs` starting from initial spanning set
`init` and zero counters (`main.tex:226-248`). -/
noncomputable def greedySpanFold (init : Finset V) (vs : List V) : GreedySpanState V :=
  vs.foldl (greedySpanStep (K := K)) ⟨init, 0, 0⟩

private theorem finrank_sup_span_singleton_of_notMem [Module.Finite K V]
    (S : Submodule K V) {v : V} (hv : v ∉ S) :
    Module.finrank K ↥(S ⊔ Submodule.span K {v}) = Module.finrank K S + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ S.zero_mem)
  have hinf : S ⊓ Submodule.span K {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxS, hxSpan⟩
    have hxSpan' : x ∈ Submodule.span K {v} := hxSpan
    rw [Submodule.mem_span_singleton] at hxSpan'
    rcases hxSpan' with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have : v ∈ S := by
        have hsmul := S.smul_mem c⁻¹ hxS
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
      exact hv this
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span K {v})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hgrass
  exact hgrass

private theorem greedySpanStep_span (st : GreedySpanState V) (v : V) :
    Submodule.span K ((greedySpanStep (K := K) st v).basis : Set V) =
      Submodule.span K (st.basis : Set V) ⊔ Submodule.span K {v} := by
  classical
  simp only [greedySpanStep]
  split_ifs with hv
  · symm
    exact sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  · rw [Finset.coe_insert, Submodule.span_insert, sup_comm]

private theorem greedySpanStep_inSpan_add_notInSpan (st : GreedySpanState V) (v : V) :
    (greedySpanStep (K := K) st v).inSpan + (greedySpanStep (K := K) st v).notInSpan =
      st.inSpan + st.notInSpan + 1 := by
  classical
  simp only [greedySpanStep]
  split_ifs <;> dsimp <;> omega

private theorem greedySpanStep_finrank_eq [Module.Finite K V] (st : GreedySpanState V) (v : V) :
    Module.finrank K ↥(Submodule.span K ((greedySpanStep (K := K) st v).basis : Set V)) +
        st.notInSpan =
      Module.finrank K ↥(Submodule.span K (st.basis : Set V)) +
        (greedySpanStep (K := K) st v).notInSpan := by
  classical
  by_cases hv : v ∈ Submodule.span K (st.basis : Set V)
  · have hstep : greedySpanStep (K := K) st v = { st with inSpan := st.inSpan + 1 } := by
      simp [greedySpanStep, hv]
    rw [hstep]
  · have hstep : greedySpanStep (K := K) st v =
        { basis := insert v st.basis, inSpan := st.inSpan, notInSpan := st.notInSpan + 1 } := by
      simp [greedySpanStep, hv]
    rw [hstep]
    dsimp only
    rw [Finset.coe_insert, Submodule.span_insert, sup_comm,
      finrank_sup_span_singleton_of_notMem _ hv]
    omega

private theorem foldl_greedySpanStep_span (st : GreedySpanState V) (vs : List V) :
    Submodule.span K ((vs.foldl (greedySpanStep (K := K)) st).basis : Set V) =
      Submodule.span K (st.basis : Set V) ⊔ Submodule.span K {v | v ∈ vs} := by
  induction vs generalizing st with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldl_cons, ih, greedySpanStep_span, List.mem_cons]
      have hset : {x : V | x = v ∨ x ∈ vs} = insert v {x | x ∈ vs} := by
        ext x; simp
      rw [hset, Submodule.span_insert, sup_assoc]

private theorem foldl_greedySpanStep_counts (st : GreedySpanState V) (vs : List V) :
    (vs.foldl (greedySpanStep (K := K)) st).inSpan +
        (vs.foldl (greedySpanStep (K := K)) st).notInSpan =
      st.inSpan + st.notInSpan + vs.length := by
  induction vs generalizing st with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldl_cons, List.length_cons, ih, greedySpanStep_inSpan_add_notInSpan]
      omega

private theorem foldl_greedySpanStep_finrank [Module.Finite K V]
    (st : GreedySpanState V) (vs : List V) :
    Module.finrank K ↥(Submodule.span K ((vs.foldl (greedySpanStep (K := K)) st).basis : Set V)) +
        st.notInSpan =
      Module.finrank K ↥(Submodule.span K (st.basis : Set V)) +
        (vs.foldl (greedySpanStep (K := K)) st).notInSpan := by
  induction vs generalizing st with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.foldl_cons]
      have h1 := ih (greedySpanStep (K := K) st v)
      have h2 := greedySpanStep_finrank_eq (K := K) st v
      apply Nat.add_right_cancel (m := (greedySpanStep (K := K) st v).notInSpan)
      calc
        Module.finrank K ↥(Submodule.span K
            ((vs.foldl (greedySpanStep (K := K)) (greedySpanStep (K := K) st v)).basis : Set V)) +
            st.notInSpan + (greedySpanStep (K := K) st v).notInSpan
          = (Module.finrank K ↥(Submodule.span K
              ((vs.foldl (greedySpanStep (K := K)) (greedySpanStep (K := K) st v)).basis : Set V)) +
              (greedySpanStep (K := K) st v).notInSpan) + st.notInSpan := by ac_rfl
        _ = (Module.finrank K ↥(Submodule.span K ((greedySpanStep (K := K) st v).basis : Set V)) +
              (vs.foldl (greedySpanStep (K := K)) (greedySpanStep (K := K) st v)).notInSpan) +
              st.notInSpan := by rw [h1]
        _ = (Module.finrank K ↥(Submodule.span K ((greedySpanStep (K := K) st v).basis : Set V)) +
              st.notInSpan) +
              (vs.foldl (greedySpanStep (K := K)) (greedySpanStep (K := K) st v)).notInSpan := by
            ac_rfl
        _ = (Module.finrank K ↥(Submodule.span K (st.basis : Set V)) +
              (greedySpanStep (K := K) st v).notInSpan) +
              (vs.foldl (greedySpanStep (K := K)) (greedySpanStep (K := K) st v)).notInSpan := by
            rw [h2]
        _ = Module.finrank K ↥(Submodule.span K (st.basis : Set V)) +
              (vs.foldl (greedySpanStep (K := K)) (greedySpanStep (K := K) st v)).notInSpan +
              (greedySpanStep (K := K) st v).notInSpan := by ac_rfl

/-- After processing `vs` from initial set `init`, the span of the final `basis` equals the join
of `span init` and `span vs`. -/
theorem greedySpanFold_span (init : Finset V) (vs : List V) :
    Submodule.span K ((greedySpanFold (K := K) init vs).basis : Set V) =
      Submodule.span K (init : Set V) ⊔ Submodule.span K {v | v ∈ vs} := by
  simpa [greedySpanFold] using foldl_greedySpanStep_span (K := K) ⟨init, 0, 0⟩ vs

/-- The two counters partition the processed list: `inSpan + notInSpan = vs.length`. -/
theorem greedySpanFold_inSpan_add_notInSpan (init : Finset V) (vs : List V) :
    (greedySpanFold (K := K) init vs).inSpan + (greedySpanFold (K := K) init vs).notInSpan =
      vs.length := by
  simpa [greedySpanFold] using foldl_greedySpanStep_counts (K := K) ⟨init, 0, 0⟩ vs

/-- **Exact streaming rank invariant**: `notInSpan` equals the exact dimension increase
`finrank(span β_final) - finrank(span init)`. -/
theorem greedySpanFold_notInSpan_eq_finrank_sub [Module.Finite K V]
    (init : Finset V) (vs : List V) :
    (greedySpanFold (K := K) init vs).notInSpan =
      Module.finrank K ↥(Submodule.span K ((greedySpanFold (K := K) init vs).basis : Set V)) -
        Module.finrank K ↥(Submodule.span K (init : Set V)) := by
  have h := foldl_greedySpanStep_finrank (K := K) ⟨init, 0, 0⟩ vs
  simp only [add_zero] at h
  change Module.finrank K ↥(Submodule.span K ((greedySpanFold (K := K) init vs).basis : Set V)) =
    Module.finrank K ↥(Submodule.span K (init : Set V)) +
      (greedySpanFold (K := K) init vs).notInSpan at h
  omega

/-- Exact formula for `inSpan`: `vs.length` minus the dimension jump. -/
theorem greedySpanFold_inSpan_eq [Module.Finite K V] (init : Finset V) (vs : List V) :
    (greedySpanFold (K := K) init vs).inSpan =
      vs.length -
        (Module.finrank K ↥(Submodule.span K ((greedySpanFold (K := K) init vs).basis : Set V)) -
          Module.finrank K ↥(Submodule.span K (init : Set V))) := by
  have hsum := greedySpanFold_inSpan_add_notInSpan (K := K) init vs
  have hnot := greedySpanFold_notInSpan_eq_finrank_sub (K := K) init vs
  omega

/-- Monotonicity of `finrank` under `greedySpanFold`: `finrank(span init) ≤ finrank(span β)`. -/
theorem finrank_init_le_greedySpanFold [Module.Finite K V] (init : Finset V) (vs : List V) :
    Module.finrank K ↥(Submodule.span K (init : Set V)) ≤
      Module.finrank K ↥(Submodule.span K ((greedySpanFold (K := K) init vs).basis : Set V)) := by
  rw [greedySpanFold_span]
  exact Submodule.finrank_mono le_sup_left

/-- If every vector in `init` and `vs` belongs to a subspace `W`, then `notInSpan` is bounded by
`finrank W - finrank(span init)` and `vs.length + finrank(span init) ≤ inSpan + finrank W`. -/
theorem greedySpanFold_bounds_of_mem_subspace [Module.Finite K V]
    (W : Submodule K V) (init : Finset V) (vs : List V)
    (hinit : ∀ v ∈ init, v ∈ W) (hvs : ∀ v ∈ vs, v ∈ W) :
    (greedySpanFold (K := K) init vs).notInSpan ≤
        Module.finrank K W - Module.finrank K ↥(Submodule.span K (init : Set V)) ∧
      vs.length + Module.finrank K ↥(Submodule.span K (init : Set V)) ≤
        (greedySpanFold (K := K) init vs).inSpan + Module.finrank K W := by
  have hle : Submodule.span K ((greedySpanFold (K := K) init vs).basis : Set V) ≤ W := by
    rw [greedySpanFold_span, sup_le_iff]
    exact ⟨Submodule.span_le.mpr fun v hv ↦ hinit v hv,
      Submodule.span_le.mpr fun v hv ↦ hvs v hv⟩
  have hfin : Module.finrank K ↥(Submodule.span K ((greedySpanFold (K := K) init vs).basis : Set V))
      ≤ Module.finrank K W := Submodule.finrank_mono hle
  have hnot := greedySpanFold_notInSpan_eq_finrank_sub (K := K) init vs
  have hsum := greedySpanFold_inSpan_add_notInSpan (K := K) init vs
  have hmon := finrank_init_le_greedySpanFold (K := K) init vs
  omega

end GreedySpan

section Algorithm1

variable {K : Type*} [Field K] {d c ε n : ℕ}

/-- Deterministic encryption of a multi-message of length `m` with explicit nonce tuple `nonces`. -/
def encryptMultiDet {m : ℕ} (key : SecretKey K d c ε) (msgs : Fin m → Fin d → K)
    (nonces : Fin m → Fin ε → K) : Fin m → Fin (eta d c ε) → K :=
  fun i ↦ encryptDet key (msgs i) (nonces i)

/-- Entrywise evaluation of `encryptMultiDet`. -/
@[simp]
theorem encryptMultiDet_apply {m : ℕ} (key : SecretKey K d c ε) (msgs : Fin m → Fin d → K)
    (nonces : Fin m → Fin ε → K) (i : Fin m) :
    encryptMultiDet key msgs nonces i = encryptDet key (msgs i) (nonces i) := by
  rfl

/-- Consecutive ciphertext differences `δ_i = c_{i+1} - c_i` for `0 ≤ i < n`
(Algorithm 1, lines 2–4, `main.tex:227-230`). -/
def ciphertextDiffs (ct : Fin (n + 1) → Fin (eta d c ε) → K) :
    Fin n → Fin (eta d c ε) → K :=
  fun i ↦ ct i.succ - ct i.castSucc

/-- Evaluation of `ciphertextDiffs` on an encrypted multi-message: each difference equals
`activeEmbed (diffActive ...) ᵥ* M⁻¹`. -/
theorem ciphertextDiffs_encryptMultiDet (key : SecretKey K d c ε)
    (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K) (i : Fin n) :
    ciphertextDiffs (encryptMultiDet key msgs nonces) i =
      ((vecMulInvEquiv key.M).toLinearMap.comp (activeEmbed K d c ε))
        (diffActive (msgs i.succ) (msgs i.castSucc) (nonces i.succ) (nonces i.castSucc)) := by
  simp only [ciphertextDiffs, encryptMultiDet]
  rw [encryptDet_sub_encryptDet, diffPreprocess_eq_activeEmbed]
  simp [vecMulInvEquiv_apply]

/-- Active-coordinate consecutive differences of a message-nonce pair `(msgs, nonces)`. -/
def activeDiffs (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K) :
    Fin n → ActiveVec K d ε :=
  fun i ↦ diffActive (msgs i.succ) (msgs i.castSucc) (nonces i.succ) (nonces i.castSucc)

/-- Evaluation of `activeDiffs` at index `i`. -/
@[simp]
theorem activeDiffs_apply (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K)
    (i : Fin n) :
    activeDiffs msgs nonces i =
      diffActive (msgs i.succ) (msgs i.castSucc) (nonces i.succ) (nonces i.castSucc) := by
  rfl

/-- Key-independence of linear independence: any family of ciphertext differences is linearly
independent iff the corresponding active-coordinate differences `activeDiffs` are linearly
independent (independent of `s, M, w`). -/
theorem linearIndependent_ciphertextDiffs_iff {ι : Type*} (key : SecretKey K d c ε)
    (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K) (idx : ι → Fin n) :
    LinearIndependent K (fun r ↦ ciphertextDiffs (encryptMultiDet key msgs nonces) (idx r)) ↔
      LinearIndependent K (fun r ↦ activeDiffs msgs nonces (idx r)) := by
  let f := (vecMulInvEquiv key.M).toLinearMap.comp (activeEmbed K d c ε)
  have hf : Function.Injective f := by
    change Function.Injective (vecMulInvEquiv key.M ∘ activeEmbed K d c ε)
    exact (vecMulInvEquiv key.M).injective.comp (activeEmbed_injective K d c ε)
  have hfun : (fun r ↦ ciphertextDiffs (encryptMultiDet key msgs nonces) (idx r)) =
      f ∘ (fun r ↦ activeDiffs msgs nonces (idx r)) := by
    ext r j
    exact congrFun (ciphertextDiffs_encryptMultiDet key msgs nonces (idx r)) j
  rw [hfun]
  exact ⟨fun h ↦ h.of_comp f, fun h ↦ h.map' f (LinearMap.ker_eq_bot.mpr hf)⟩

/-- Key-independence of subspace dimension: the `K`-dimension spanned by any subset of ciphertext
differences equals that of the corresponding `activeDiffs` (independent of `s, M, w`). -/
theorem finrank_span_ciphertextDiffs_eq {ι : Type*} (key : SecretKey K d c ε)
    (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K) (idx : ι → Fin n) :
    Module.finrank K ↥(Submodule.span K
        (Set.range fun r ↦ ciphertextDiffs (encryptMultiDet key msgs nonces) (idx r))) =
      Module.finrank K ↥(Submodule.span K (Set.range fun r ↦ activeDiffs msgs nonces (idx r))) := by
  let f := (vecMulInvEquiv key.M).toLinearMap.comp (activeEmbed K d c ε)
  have hf : Function.Injective f := by
    change Function.Injective (vecMulInvEquiv key.M ∘ activeEmbed K d c ε)
    exact (vecMulInvEquiv key.M).injective.comp (activeEmbed_injective K d c ε)
  have hrange :
      (Set.range fun r ↦ ciphertextDiffs (encryptMultiDet key msgs nonces) (idx r)) =
        f '' Set.range (fun r ↦ activeDiffs msgs nonces (idx r)) := by
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨activeDiffs msgs nonces (idx r), ⟨r, rfl⟩,
        (ciphertextDiffs_encryptMultiDet key msgs nonces (idx r)).symm⟩
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r, ciphertextDiffs_encryptMultiDet key msgs nonces (idx r)⟩
  rw [hrange, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq.symm

/-- First `k` consecutive ciphertext differences as a family on `Fin k`. -/
def firstDiffs (ct : Fin (n + 1) → Fin (eta d c ε) → K) {k : ℕ} (hk : k ≤ n) :
    Fin k → Fin (eta d c ε) → K :=
  fun i ↦ ciphertextDiffs ct ⟨i.val, by omega⟩

/-- Key-independence of linear independence for `firstDiffs`. -/
theorem linearIndependent_firstDiffs_iff (key : SecretKey K d c ε)
    (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K)
    {k : ℕ} (hk : k ≤ n) :
    LinearIndependent K (firstDiffs (encryptMultiDet key msgs nonces) hk) ↔
      LinearIndependent K (fun i : Fin k ↦ activeDiffs msgs nonces ⟨i.val, by omega⟩) :=
  linearIndependent_ciphertextDiffs_iff key msgs nonces (fun i : Fin k ↦ ⟨i.val, by omega⟩)

/-- Final state of **Algorithm 1** (`main.tex:221-255`): initialize `β = {δ_0, ..., δ_{ε-1}}`,
then process `δ_ε, ..., δ_{3ε-1}` (`2ε` iterations) updating `in_span_cnt` and
`not_in_span_cnt`. -/
noncomputable def algorithm1State (ct : Fin (n + 1) → Fin (eta d c ε) → K) (h3 : 3 * ε ≤ n) :
    GreedySpanState (Fin (eta d c ε) → K) := by
  classical
  exact greedySpanFold (K := K)
    (Finset.univ.image (firstDiffs ct (by omega : ε ≤ n)))
    (List.ofFn fun j : Fin (2 * ε) ↦ ciphertextDiffs ct ⟨ε + j.val, by omega⟩)

/-- **Algorithm 1** (`\label{algo1}`, `main.tex:221-255`): returns `false` (`0`) if
`in_span_cnt ≥ ε` and `true` (`1`) otherwise. -/
noncomputable def algorithm1 (ct : Fin (n + 1) → Fin (eta d c ε) → K) (h3 : 3 * ε ≤ n) : Bool :=
  decide ((algorithm1State ct h3).inSpan < ε)

/-- In Algorithm 1, the two counters sum to `2 * ε` (the loop length for `i = ε .. 3ε - 1`). -/
theorem algorithm1State_inSpan_add_notInSpan (ct : Fin (n + 1) → Fin (eta d c ε) → K)
    (h3 : 3 * ε ≤ n) :
    (algorithm1State ct h3).inSpan + (algorithm1State ct h3).notInSpan = 2 * ε := by
  simpa [algorithm1State] using greedySpanFold_inSpan_add_notInSpan (K := K)
    (by classical exact Finset.univ.image (firstDiffs ct (by omega : ε ≤ n)))
    (List.ofFn fun j : Fin (2 * ε) ↦ ciphertextDiffs ct ⟨ε + j.val, by omega⟩)

/-- The final spanning set `β` of Algorithm 1 spans precisely the first `3 * ε` differences. -/
theorem algorithm1State_span (ct : Fin (n + 1) → Fin (eta d c ε) → K) (h3 : 3 * ε ≤ n) :
    Submodule.span K ((algorithm1State ct h3).basis : Set (Fin (eta d c ε) → K)) =
      Submodule.span K (Set.range (firstDiffs ct h3)) := by
  classical
  rw [algorithm1State, greedySpanFold_span]
  have h1 : ((Finset.univ.image (firstDiffs ct (by omega : ε ≤ n)) :
      Finset (Fin (eta d c ε) → K)) : Set (Fin (eta d c ε) → K)) =
      Set.range (firstDiffs ct (by omega : ε ≤ n)) := by
    ext x; simp
  have h2 : {v : Fin (eta d c ε) → K |
      v ∈ List.ofFn fun j : Fin (2 * ε) ↦ ciphertextDiffs ct ⟨ε + j.val, by omega⟩} =
      Set.range fun j : Fin (2 * ε) ↦ ciphertextDiffs ct ⟨ε + j.val, by omega⟩ := by
    ext x; simp
  rw [h1, h2, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_range, firstDiffs]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨i.val, by omega⟩, rfl⟩
    · exact ⟨⟨ε + j.val, by omega⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < ε
    · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
    · exact Or.inr ⟨⟨i.val - ε, by omega⟩, by congr 1; ext; dsimp; omega⟩

/-- Exact rank-jump formula for Algorithm 1:
`not_in_span_cnt = finrank(span {δ_0, ..., δ_{3ε-1}}) - finrank(span {δ_0, ..., δ_{ε-1}})`. -/
theorem algorithm1State_notInSpan_eq_finrank_sub (ct : Fin (n + 1) → Fin (eta d c ε) → K)
    (h3 : 3 * ε ≤ n) :
    (algorithm1State ct h3).notInSpan =
      Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct h3))) -
        Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct (by omega : ε ≤ n)))) := by
  classical
  have h := greedySpanFold_notInSpan_eq_finrank_sub (K := K)
    (Finset.univ.image (firstDiffs ct (by omega : ε ≤ n)))
    (List.ofFn fun j : Fin (2 * ε) ↦ ciphertextDiffs ct ⟨ε + j.val, by omega⟩)
  change (algorithm1State ct h3).notInSpan =
    Module.finrank K ↥(Submodule.span K ((algorithm1State ct h3).basis :
      Set (Fin (eta d c ε) → K))) -
    Module.finrank K ↥(Submodule.span K
      ((Finset.univ.image (firstDiffs ct (by omega : ε ≤ n)) :
        Finset (Fin (eta d c ε) → K)) : Set (Fin (eta d c ε) → K))) at h
  have h1 : ((Finset.univ.image (firstDiffs ct (by omega : ε ≤ n)) :
      Finset (Fin (eta d c ε) → K)) : Set (Fin (eta d c ε) → K)) =
      Set.range (firstDiffs ct (by omega : ε ≤ n)) := by
    ext x; simp
  rw [algorithm1State_span, h1] at h
  exact h

/-- Exact characterization of when Algorithm 1 outputs `0` (`false`): iff the rank of the first
`3ε` differences exceeds the rank of the first `ε` differences by at most `ε`. -/
theorem algorithm1_eq_false_iff (ct : Fin (n + 1) → Fin (eta d c ε) → K) (h3 : 3 * ε ≤ n) :
    algorithm1 ct h3 = false ↔
      Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct h3))) ≤
        Module.finrank K ↥(Submodule.span K
          (Set.range (firstDiffs ct (by omega : ε ≤ n)))) + ε := by
  have hsum := algorithm1State_inSpan_add_notInSpan ct h3
  have hnot := algorithm1State_notInSpan_eq_finrank_sub ct h3
  have hmon :
      Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct (by omega : ε ≤ n)))) ≤
        Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct h3))) := by
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  simp only [algorithm1, decide_eq_false_iff_not, not_lt]
  omega

/-- Exact characterization of when Algorithm 1 outputs `1` (`true`): iff the rank increases by
at least `ε + 1` from the first `ε` differences to the first `3ε` differences. -/
theorem algorithm1_eq_true_iff (ct : Fin (n + 1) → Fin (eta d c ε) → K) (h3 : 3 * ε ≤ n) :
    algorithm1 ct h3 = true ↔
      Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct (by omega : ε ≤ n)))) + ε <
        Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct h3))) := by
  have h := algorithm1_eq_false_iff ct h3
  cases hval : algorithm1 ct h3 <;> simp [hval] at h ⊢ <;> omega

/-- **Key invariance of Algorithm 1**: for any fixed messages and nonces, Algorithm 1 produces the
exact same output bit under any two secret keys `key₁, key₂`. -/
theorem algorithm1_encryptMultiDet_key_indep (key₁ key₂ : SecretKey K d c ε)
    (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K) (h3 : 3 * ε ≤ n) :
    algorithm1 (encryptMultiDet key₁ msgs nonces) h3 =
      algorithm1 (encryptMultiDet key₂ msgs nonces) h3 := by
  have h3eq := finrank_span_ciphertextDiffs_eq key₁ msgs nonces
    (fun i : Fin (3 * ε) ↦ ⟨i.val, by omega⟩)
  have h3eq' := finrank_span_ciphertextDiffs_eq key₂ msgs nonces
    (fun i : Fin (3 * ε) ↦ ⟨i.val, by omega⟩)
  have h1eq := finrank_span_ciphertextDiffs_eq key₁ msgs nonces
    (fun i : Fin ε ↦ ⟨i.val, by omega⟩)
  have h1eq' := finrank_span_ciphertextDiffs_eq key₂ msgs nonces
    (fun i : Fin ε ↦ ⟨i.val, by omega⟩)
  have hiff₁ := algorithm1_eq_true_iff (encryptMultiDet key₁ msgs nonces) h3
  have hiff₂ := algorithm1_eq_true_iff (encryptMultiDet key₂ msgs nonces) h3
  change _ ↔ Module.finrank K ↥(Submodule.span K (Set.range fun i : Fin ε ↦
      ciphertextDiffs (encryptMultiDet key₁ msgs nonces) ⟨i.val, by omega⟩)) + ε <
    Module.finrank K ↥(Submodule.span K (Set.range fun i : Fin (3 * ε) ↦
      ciphertextDiffs (encryptMultiDet key₁ msgs nonces) ⟨i.val, by omega⟩)) at hiff₁
  change _ ↔ Module.finrank K ↥(Submodule.span K (Set.range fun i : Fin ε ↦
      ciphertextDiffs (encryptMultiDet key₂ msgs nonces) ⟨i.val, by omega⟩)) + ε <
    Module.finrank K ↥(Submodule.span K (Set.range fun i : Fin (3 * ε) ↦
      ciphertextDiffs (encryptMultiDet key₂ msgs nonces) ⟨i.val, by omega⟩)) at hiff₂
  rw [h3eq, h1eq] at hiff₁
  rw [h3eq', h1eq'] at hiff₂
  exact Bool.eq_iff_iff.mpr (hiff₁.trans hiff₂.symm)

/-- The all-zero multi-message `a = (0, ..., 0)` submitted by the adversary (`main.tex:153`). -/
def zeroMultiMessage (K : Type*) [Zero K] (d m : ℕ) : Fin m → Fin d → K :=
  fun _ _ ↦ 0

/-- Every entry of `zeroMultiMessage` is the zero vector. -/
@[simp]
theorem zeroMultiMessage_apply (K : Type*) [Zero K] (d m : ℕ) (i : Fin m) :
    zeroMultiMessage K d m i = 0 := by
  rfl

/-- **Deterministic bound on constant multi-messages**: whenever all messages are identical,
`in_span_cnt ≥ ε + finrank(span {δ_0, ..., δ_{ε-1}}) ≥ ε` and Algorithm 1 returns `0` (`false`)
for every secret key and every nonce tuple (`main.tex:202-208`). -/
theorem algorithm1_const_msg (key : SecretKey K d c ε) (m₀ : Fin d → K)
    (nonces : Fin (n + 1) → Fin ε → K) (h3 : 3 * ε ≤ n) :
    ε + Module.finrank K ↥(Submodule.span K
        (Set.range (firstDiffs (encryptMultiDet key (fun _ ↦ m₀) nonces) (by omega : ε ≤ n)))) ≤
        (algorithm1State (encryptMultiDet key (fun _ ↦ m₀) nonces) h3).inSpan ∧
      algorithm1 (encryptMultiDet key (fun _ ↦ m₀) nonces) h3 = false := by
  have hle : Submodule.span K
      (Set.range (firstDiffs (encryptMultiDet key (fun _ ↦ m₀) nonces) h3)) ≤
      nonceSubspace key.M := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact encryptDet_sub_same_msg_mem_nonceSubspace key m₀ _ _
  have hfin :
      Module.finrank K ↥(Submodule.span K
        (Set.range (firstDiffs (encryptMultiDet key (fun _ ↦ m₀) nonces) h3))) ≤ ε := by
    simpa [finrank_nonceSubspace] using Submodule.finrank_mono hle
  have hsum := algorithm1State_inSpan_add_notInSpan (encryptMultiDet key (fun _ ↦ m₀) nonces) h3
  have hnot := algorithm1State_notInSpan_eq_finrank_sub
    (encryptMultiDet key (fun _ ↦ m₀) nonces) h3
  have hmon :
      Module.finrank K ↥(Submodule.span K
        (Set.range (firstDiffs (encryptMultiDet key (fun _ ↦ m₀) nonces) (by omega : ε ≤ n)))) ≤
      Module.finrank K ↥(Submodule.span K
        (Set.range (firstDiffs (encryptMultiDet key (fun _ ↦ m₀) nonces) h3))) := by
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  have hin : ε + Module.finrank K ↥(Submodule.span K
      (Set.range (firstDiffs (encryptMultiDet key (fun _ ↦ m₀) nonces) (by omega : ε ≤ n)))) ≤
      (algorithm1State (encryptMultiDet key (fun _ ↦ m₀) nonces) h3).inSpan := by
    omega
  refine ⟨hin, ?_⟩
  simp only [algorithm1, decide_eq_false_iff_not, not_lt]
  omega

/-- **Deterministic success of Algorithm 1 on `b = 0` (`a = zeroMultiMessage`)**:
Algorithm 1 outputs `0` (`false`) with certainty for every secret key and every nonce tuple
(`main.tex:202-208, 249-250`). -/
theorem algorithm1_zeroMultiMessage (key : SecretKey K d c ε)
    (nonces : Fin (n + 1) → Fin ε → K) (h3 : 3 * ε ≤ n) :
    algorithm1 (encryptMultiDet key (zeroMultiMessage K d (n + 1)) nonces) h3 = false :=
  (algorithm1_const_msg key 0 nonces h3).2

/-- When at least one of the initial `ε` ciphertext differences is nonzero on `zeroMultiMessage`,
`in_span_cnt` strictly exceeds `ε` (satisfying the strict inequality in prose `main.tex:199`). -/
theorem algorithm1_zeroMultiMessage_inSpan_gt_of_ne_zero (key : SecretKey K d c ε)
    (nonces : Fin (n + 1) → Fin ε → K) (h3 : 3 * ε ≤ n)
    {i : Fin ε} (hni : nonces ⟨i.val + 1, by omega⟩ ≠ nonces ⟨i.val, by omega⟩) :
    ε < (algorithm1State
      (encryptMultiDet key (zeroMultiMessage K d (n + 1)) nonces) h3).inSpan := by
  have hzero_eq : zeroMultiMessage K d (n + 1) = fun _ ↦ (0 : Fin d → K) := by
    ext k j; rfl
  rw [hzero_eq]
  have hge := (algorithm1_const_msg key 0 nonces h3).1
  have hne : firstDiffs (encryptMultiDet key (fun _ ↦ (0 : Fin d → K)) nonces)
      (by omega : ε ≤ n) i ≠ 0 := by
    intro hzero
    have hdiff := ciphertextDiffs_encryptMultiDet key (fun _ ↦ (0 : Fin d → K)) nonces
      ⟨i.val, by omega⟩
    change firstDiffs (encryptMultiDet key (fun _ ↦ (0 : Fin d → K)) nonces)
      (by omega : ε ≤ n) i = _ at hdiff
    rw [hzero] at hdiff
    have hinj : Function.Injective
        ((vecMulInvEquiv key.M).toLinearMap.comp (activeEmbed K d c ε)) := by
      change Function.Injective (vecMulInvEquiv key.M ∘ activeEmbed K d c ε)
      exact (vecMulInvEquiv key.M).injective.comp (activeEmbed_injective K d c ε)
    have hact : diffActive (0 : Fin d → K) 0 (nonces ⟨i.val + 1, by omega⟩)
        (nonces ⟨i.val, by omega⟩) = 0 := hinj (by simpa using hdiff.symm)
    have hsub : nonces ⟨i.val + 1, by omega⟩ - nonces ⟨i.val, by omega⟩ = 0 := by
      have := congrArg (fun v : ActiveVec K d ε ↦ v.2.2) hact
      simpa using this
    exact hni (sub_eq_zero.mp hsub)
  have hpos : 0 < Module.finrank K ↥(Submodule.span K
      (Set.range (firstDiffs (encryptMultiDet key (fun _ ↦ (0 : Fin d → K)) nonces)
        (by omega : ε ≤ n)))) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨_, Submodule.subset_span ⟨i, rfl⟩⟩, by simpa using hne⟩
  omega

/-- **Sufficient linear-independence criterion for Algorithm 1 to output `1` (`true`)**:
if the first `2 * ε + 1` differences are linearly independent (with `3 * ε ≤ n` and `1 ≤ ε`),
then `in_span_cnt < ε` and Algorithm 1 returns `true`. -/
theorem algorithm1_eq_true_of_linearIndependent (ct : Fin (n + 1) → Fin (eta d c ε) → K)
    (hε : 1 ≤ ε) (h3 : 3 * ε ≤ n)
    (hli : LinearIndependent K (firstDiffs ct (by omega : 2 * ε + 1 ≤ n))) :
    algorithm1 ct h3 = true := by
  classical
  rw [algorithm1_eq_true_iff]
  have hle1 : Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct (by omega : ε ≤ n)))) ≤
      ε := by
    have h := finrank_span_le_card (R := K) (Set.range (firstDiffs ct (by omega : ε ≤ n)))
    have hto : (Set.range (firstDiffs ct (by omega : ε ≤ n))).toFinset =
        Finset.univ.image (firstDiffs ct (by omega : ε ≤ n)) := by
      ext x; simp
    have hcard : (Set.range (firstDiffs ct (by omega : ε ≤ n))).toFinset.card ≤ ε := by
      rw [hto]
      exact Finset.card_image_le.trans (by simp)
    exact h.trans hcard
  have hge2 : 2 * ε + 1 ≤
      Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct h3))) := by
    have h2 : Module.finrank K ↥(Submodule.span K
        (Set.range (firstDiffs ct (by omega : 2 * ε + 1 ≤ n)))) = 2 * ε + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hsub : Submodule.span K (Set.range (firstDiffs ct (by omega : 2 * ε + 1 ≤ n))) ≤
        Submodule.span K (Set.range (firstDiffs ct h3)) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.val, by omega⟩, rfl⟩
    exact h2 ▸ Submodule.finrank_mono hsub
  omega

/-- **Sharp parameter boundary (`d < ε`)**: if `d < ε` and the first `ε` ciphertext differences
are linearly independent, then every difference lies in the `(d + 1 + ε)`-dimensional active
subspace (whose dimension is `≤ 2ε`), forcing Algorithm 1 to output `0` (`false`) regardless of
the underlying messages. -/
theorem algorithm1_eq_false_of_lt (key : SecretKey K d c ε)
    (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K)
    (hd : d < ε) (h3 : 3 * ε ≤ n)
    (hinit : LinearIndependent K
      (firstDiffs (encryptMultiDet key msgs nonces) (by omega : ε ≤ n))) :
    algorithm1 (encryptMultiDet key msgs nonces) h3 = false := by
  rw [algorithm1_eq_false_iff]
  have h1 : Module.finrank K ↥(Submodule.span K
      (Set.range (firstDiffs (encryptMultiDet key msgs nonces) (by omega : ε ≤ n)))) = ε := by
    rw [finrank_span_eq_card hinit, Fintype.card_fin]
  have hle : Submodule.span K (Set.range (firstDiffs (encryptMultiDet key msgs nonces) h3)) ≤
      activeSubspace key.M := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact encryptDet_sub_mem_activeSubspace key _ _ _ _
  have h2 : Module.finrank K ↥(Submodule.span K
      (Set.range (firstDiffs (encryptMultiDet key msgs nonces) h3))) ≤ d + 1 + ε := by
    simpa [finrank_activeSubspace] using Submodule.finrank_mono hle
  omega

end Algorithm1

section CanonicalDistinctMessages

/-- Explicit pairwise-distinct multi-message `b` of length `m` in `K^d` whose first `d + 1`
consecutive differences span the entire `(d + 1)`-dimensional message-plus-norm block:
- `b_0 = 0`,
- `b_k = ∑_{j < k} e_j` for `1 ≤ k ≤ d`,
- `b_{d+1} = b_d + e_0` (first coordinate `2`, others `1`),
- `b_k = (k + 1) e_0` for `k ≥ d + 2`. -/
def canonicalDistinctMultiMsg (K : Type*) [Semiring K] (d m : ℕ) : Fin m → Fin d → K :=
  fun k j ↦
    if k.val = 0 then 0
    else if k.val ≤ d then if j.val < k.val then 1 else 0
    else if k.val = d + 1 then if j.val = 0 then 2 else 1
    else if j.val = 0 then (k.val + 1 : K) else 0

/-- Prefix compatibility of `canonicalDistinctMultiMsg`: entries depend only on the numerical
index `i.val`, not on the total length `m`. -/
theorem canonicalDistinctMultiMsg_cast_val (K : Type*) [Semiring K] {d m₁ m₂ : ℕ}
    (i : Fin m₁) (h : i.val < m₂) :
    canonicalDistinctMultiMsg K d m₂ ⟨i.val, h⟩ = canonicalDistinctMultiMsg K d m₁ i := by
  ext j
  simp [canonicalDistinctMultiMsg]

/-- Over a characteristic-zero ring with `1 ≤ d`, all entries of `canonicalDistinctMultiMsg` are
pairwise distinct (matching `main.tex:153`). -/
theorem canonicalDistinctMultiMsg_injective (K : Type*) [Semiring K] [CharZero K]
    {d m : ℕ} (hd : 1 ≤ d) :
    Function.Injective (canonicalDistinctMultiMsg K d m) := by
  intro a b hab
  have h0 : canonicalDistinctMultiMsg K d m a ⟨0, hd⟩ =
      canonicalDistinctMultiMsg K d m b ⟨0, hd⟩ := congrFun hab ⟨0, hd⟩
  have hval : ∀ k : Fin m, canonicalDistinctMultiMsg K d m k ⟨0, hd⟩ =
      if k.val = 0 then (0 : K)
      else if k.val ≤ d then 1
      else if k.val = d + 1 then 2
      else (k.val + 1 : K) := by
    intro k
    simp only [canonicalDistinctMultiMsg]
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · by_cases hkd : k.val ≤ d
      · have hpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        simp [hk0, hkd, hpos]
      · by_cases hkd1 : k.val = d + 1
        · simp [hkd1]
        · simp [hk0, hkd, hkd1]
  rw [hval a, hval b] at h0
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · exact Fin.ext (ha0.trans hb0.symm)
  · exfalso
    simp only [ha0, ↓reduceIte, hb0] at h0
    split_ifs at h0
    · exact zero_ne_one h0
    · exact (by norm_num : (0 : K) ≠ 2) h0
    · exact Nat.cast_add_one_ne_zero b.val h0.symm
  · exfalso
    simp only [ha0, ↓reduceIte, hb0] at h0
    split_ifs at h0
    · exact one_ne_zero h0
    · exact (by norm_num : (2 : K) ≠ 0) h0
    · exact Nat.cast_add_one_ne_zero a.val h0
  · by_cases had : a.val ≤ d <;> by_cases hbd : b.val ≤ d
    · apply Fin.ext
      by_contra hne
      wlog hlt : a.val < b.val generalizing a b
      · exact this hab.symm h0.symm hb0 ha0 hbd had (Ne.symm hne) (by omega)
      have hj := congrFun hab ⟨a.val, by omega⟩
      simp only [canonicalDistinctMultiMsg, ha0, ↓reduceIte, had, lt_irrefl, hb0, hbd, hlt] at hj
      exact zero_ne_one hj
    · exfalso
      simp only [ha0, ↓reduceIte, had, hb0, hbd] at h0
      split_ifs at h0 with hbd1
      · exact (by norm_num : (1 : K) ≠ 2) h0
      · have hnat : (1 : ℕ) = b.val + 1 := by exact_mod_cast h0
        omega
    · exfalso
      simp only [ha0, ↓reduceIte, had, hb0, hbd] at h0
      split_ifs at h0 with had1
      · exact (by norm_num : (2 : K) ≠ 1) h0
      · have hnat : a.val + 1 = (1 : ℕ) := by exact_mod_cast h0
        omega
    · by_cases had1 : a.val = d + 1 <;> by_cases hbd1 : b.val = d + 1
      · exact Fin.ext (had1.trans hbd1.symm)
      · exfalso
        have h0' : (2 : K) = (b.val + 1 : K) := by
          simpa [ha0, had, had1, hb0, hbd, hbd1] using h0
        have hnat : (2 : ℕ) = b.val + 1 := by exact_mod_cast h0'
        omega
      · exfalso
        have h0' : (a.val + 1 : K) = (2 : K) := by
          simpa [ha0, had, had1, hb0, hbd, hbd1] using h0
        have hnat : a.val + 1 = (2 : ℕ) := by exact_mod_cast h0'
        omega
      · have h0' : (a.val + 1 : K) = (b.val + 1 : K) := by
          simpa [ha0, had, had1, hb0, hbd, hbd1] using h0
        have hnat : a.val + 1 = b.val + 1 := by exact_mod_cast h0'
        exact Fin.ext (by omega)

private theorem sqNorm_canonical_le {K : Type*} [CommSemiring K] {d m : ℕ}
    (k : Fin m) (hk : k.val ≤ d) :
    sqNorm (canonicalDistinctMultiMsg K d m k) = (k.val : K) := by
  rw [sqNorm_eq_sum]
  by_cases hk0 : k.val = 0
  · simp [canonicalDistinctMultiMsg, hk0]
  · simp only [canonicalDistinctMultiMsg, hk0, ↓reduceIte, hk]
    have hsum : (∑ j : Fin d, (if j.val < k.val then (1 : K) else 0) ^ 2) =
        ∑ j : Fin d, if j.val < k.val then (1 : K) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsum, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j : Fin d ↦ j.val < k.val).card = k.val := by
      calc (Finset.univ.filter fun j : Fin d ↦ j.val < k.val).card
          = (Finset.range k.val).card := by
            refine Finset.card_bij (fun (j : Fin d) _ ↦ j.val) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr hj
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro r hr
              rw [Finset.mem_range] at hr
              exact ⟨⟨r, by omega⟩, by simp [hr], rfl⟩
        _ = k.val := Finset.card_range _
    rw [hcard]

private theorem sqNorm_canonical_succ_d {K : Type*} [CommSemiring K] {d m : ℕ}
    (hd : 1 ≤ d) (k : Fin m) (hk : k.val = d + 1) :
    sqNorm (canonicalDistinctMultiMsg K d m k) = (d : K) + 3 := by
  rw [sqNorm_eq_sum]
  have h1 : ¬ d + 1 = 0 := by omega
  have h2 : ¬ d + 1 ≤ d := by omega
  simp only [canonicalDistinctMultiMsg, hk, h1, h2, ↓reduceIte]
  have h0mem : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0mem]
  have hrest : ∑ j ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
      (if j.val = 0 then (2 : K) else 1) ^ 2 = ((d - 1 : ℕ) : K) := by
    have h1 : ∀ j ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
        (if j.val = 0 then (2 : K) else 1) ^ 2 = 1 := by
      intro j hj
      have hj0 : j.val ≠ 0 := by
        intro h; exact (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [hj0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem h0mem,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hrest]
  simp only [↓reduceIte]
  have hdcast : ((d - 1 : ℕ) : K) + 1 = (d : K) := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  calc (2 : K) ^ 2 + ((d - 1 : ℕ) : K) = (((d - 1 : ℕ) : K) + 1) + 3 := by ring
    _ = (d : K) + 3 := by rw [hdcast]

private theorem canonicalDistinctMultiMsg_msgProj_lt {K : Type*} [Field K]
    {d ε n : ℕ} (nonces : Fin (n + 1) → Fin ε → K) (i : Fin n) (hi : i.val < d) :
    activeMsgProj K d ε
      (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces i) =
      (Pi.single ⟨i.val, hi⟩ (-2 : K), (1 : K)) := by
  simp only [activeDiffs, activeMsgProj_diffActive]
  refine Prod.ext ?_ ?_
  · ext j
    have hsucc_le : i.val + 1 ≤ d := by omega
    have hcast_le : i.val ≤ d := by omega
    have hsucc_ne : ¬ i.val + 1 = 0 := by omega
    by_cases hij : j = ⟨i.val, hi⟩
    · subst hij
      simp only [Pi.single_eq_same, canonicalDistinctMultiMsg, Fin.val_succ, Fin.val_castSucc,
        hsucc_ne, hsucc_le, ↓reduceIte, lt_add_one]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp [hi0, hcast_le]
    · simp only [Pi.single_eq_of_ne hij, canonicalDistinctMultiMsg, Fin.val_succ, Fin.val_castSucc,
        hsucc_ne, hsucc_le, ↓reduceIte]
      have hne : j.val ≠ i.val := fun h ↦ hij (Fin.ext h)
      by_cases hi0 : i.val = 0
      · have hnot : ¬ j.val < 0 + 1 := by omega
        simp [hi0, hnot]
      · simp only [hi0, hcast_le, ↓reduceIte]
        by_cases hjlt : j.val < i.val
        · have hjlt' : j.val < i.val + 1 := by omega
          simp [hjlt, hjlt']
        · have hjlt' : ¬ j.val < i.val + 1 := by omega
          simp [hjlt, hjlt']
  · rw [sqNorm_canonical_le _ (by simp; omega), sqNorm_canonical_le _ (by simp; omega)]
    simp

private theorem canonicalDistinctMultiMsg_msgProj_eq_d {K : Type*} [Field K]
    {d ε n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n) (nonces : Fin (n + 1) → Fin ε → K) :
    activeMsgProj K d ε
      (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces ⟨d, by omega⟩) =
      (Pi.single ⟨0, hd⟩ (-2 : K), (3 : K)) := by
  simp only [activeDiffs, activeMsgProj_diffActive]
  refine Prod.ext ?_ ?_
  · ext j
    have hsucc_val : (⟨d, by omega⟩ : Fin n).succ.val = d + 1 := by simp
    have hcast_val : (⟨d, by omega⟩ : Fin n).castSucc.val = d := by simp
    have hdpos : 0 < d := by omega
    by_cases hj0 : j = ⟨0, hd⟩
    · subst hj0
      simp only [Pi.single_eq_same, canonicalDistinctMultiMsg, hsucc_val, hcast_val]
      have h1 : ¬ d + 1 = 0 := by omega
      have h2 : ¬ d + 1 ≤ d := by omega
      have h3 : ¬ d = 0 := by omega
      simp only [h1, ↓reduceIte, h2, h3, le_refl, hdpos]
      ring
    · have hjv : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp only [Pi.single_eq_of_ne hj0, canonicalDistinctMultiMsg, hsucc_val, hcast_val, hjv]
      have h1 : ¬ d + 1 = 0 := by omega
      have h2 : ¬ d + 1 ≤ d := by omega
      have h3 : ¬ d = 0 := by omega
      simp only [h1, ↓reduceIte, h2, h3, le_refl, j.isLt]
      ring
  · rw [sqNorm_canonical_succ_d hd _ (by simp), sqNorm_canonical_le _ (by simp)]
    simp

/-- For `1 ≤ d` and any `k ≤ d + 1` with `k ≤ n`, the first `k` message-block projections of
`canonicalDistinctMultiMsg` consecutive differences are linearly independent in `K^{d + 1}`
over any field of characteristic `≠ 2`. -/
theorem canonicalDistinctMultiMsg_msgProj_linearIndependent {K : Type*} [Field K] [NeZero (2 : K)]
    {d ε n k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d + 1) (hn : k ≤ n)
    (nonces : Fin (n + 1) → Fin ε → K) :
    LinearIndependent K (fun i : Fin k ↦
      activeMsgProj K d ε
        (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces ⟨i.val, by omega⟩)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  by_cases hkd : k ≤ d
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hfst := congrFun (congrArg Prod.fst hg) ⟨i.val, by omega⟩
    rw [Prod.fst_sum, Finset.sum_apply] at hfst
    have hterm : ∀ r : Fin k,
        (g r • (activeMsgProj K d ε
          (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces ⟨r.val, by omega⟩)).1)
          ⟨i.val, by omega⟩ = if r = i then g r * (-2 : K) else 0 := by
      intro r
      rw [canonicalDistinctMultiMsg_msgProj_lt nonces ⟨r.val, by omega⟩ (by dsimp; omega)]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hri : r = i
      · subst hri; simp
      · have hne : (⟨i.val, by omega⟩ : Fin d) ≠ ⟨r.val, by omega⟩ :=
          fun h ↦ hri (Fin.ext (congrArg Fin.val h).symm)
        simp [hri, hne]
    simp only [Prod.smul_fst, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Prod.fst_zero, Pi.zero_apply, mul_eq_zero] at hfst
    exact hfst.resolve_right (neg_ne_zero.mpr h2)
  · have hk_eq : k = d + 1 := by omega
    subst hk_eq
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hfst : ∀ j : Fin d,
        (∑ i : Fin (d + 1), g i •
          (activeMsgProj K d ε
            (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces
              ⟨i.val, by omega⟩)).1) j = 0 := by
      intro j
      have := congrArg Prod.fst hg
      rw [Prod.fst_sum] at this
      simpa [Prod.smul_fst] using congrFun this j
    have hsnd : ∑ i : Fin (d + 1), g i *
        (activeMsgProj K d ε
          (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces
            ⟨i.val, by omega⟩)).2 = 0 := by
      have := congrArg Prod.snd hg
      rw [Prod.snd_sum] at this
      simpa [Prod.smul_snd, smul_eq_mul] using this
    have hlast_idx : (⟨(Fin.last d).val, by omega⟩ : Fin n) = ⟨d, by omega⟩ := by
      ext; simp
    have hval_j : ∀ j : Fin d, j ≠ ⟨0, hd⟩ → g j.castSucc = 0 := by
      intro j hj0
      have hj := hfst j
      rw [Fin.sum_univ_castSucc, Pi.add_apply, Finset.sum_apply] at hj
      have hcast_eq : ∀ x : Fin d,
          (g x.castSucc • (activeMsgProj K d ε
            (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces
              ⟨x.castSucc.val, by omega⟩)).1) j =
            if x = j then g x.castSucc * (-2 : K) else 0 := by
        intro x
        rw [canonicalDistinctMultiMsg_msgProj_lt nonces ⟨x.castSucc.val, by omega⟩ (by simp)]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.val_castSucc, Fin.eta]
        by_cases hxj : x = j
        · subst hxj; simp
        · simp [hxj, Ne.symm hxj]
      have hlast_eq :
          (g (Fin.last d) • (activeMsgProj K d ε
            (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces
              ⟨(Fin.last d).val, by omega⟩)).1) j = 0 := by
        rw [hlast_idx, canonicalDistinctMultiMsg_msgProj_eq_d hd hn nonces]
        simp [hj0]
      simp only [hcast_eq, hlast_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        add_zero, mul_eq_zero] at hj
      exact hj.resolve_right (neg_ne_zero.mpr h2)
    have h0eq : g (⟨0, hd⟩ : Fin d).castSucc + g (Fin.last d) = 0 := by
      have h0 := hfst ⟨0, hd⟩
      rw [Fin.sum_univ_castSucc, Pi.add_apply, Finset.sum_apply] at h0
      have hcast_eq : ∀ x : Fin d,
          (g x.castSucc • (activeMsgProj K d ε
            (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces
              ⟨x.castSucc.val, by omega⟩)).1) ⟨0, hd⟩ =
            if x = ⟨0, hd⟩ then g x.castSucc * (-2 : K) else 0 := by
        intro x
        rw [canonicalDistinctMultiMsg_msgProj_lt nonces ⟨x.castSucc.val, by omega⟩ (by simp)]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.val_castSucc, Fin.eta]
        by_cases hx0 : x = ⟨0, hd⟩
        · subst hx0; simp
        · simp [hx0, Ne.symm hx0]
      have hlast_eq :
          (g (Fin.last d) • (activeMsgProj K d ε
            (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces
              ⟨(Fin.last d).val, by omega⟩)).1) ⟨0, hd⟩ = g (Fin.last d) * (-2 : K) := by
        rw [hlast_idx, canonicalDistinctMultiMsg_msgProj_eq_d hd hn nonces]
        simp
      simp only [hcast_eq, hlast_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      have hfac : (g (⟨0, hd⟩ : Fin d).castSucc + g (Fin.last d)) * (-2 : K) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_right (neg_ne_zero.mpr h2)
    have hnormeq : g (⟨0, hd⟩ : Fin d).castSucc + 3 * g (Fin.last d) = 0 := by
      rw [Fin.sum_univ_castSucc] at hsnd
      have hcast_eq : ∀ x : Fin d,
          g x.castSucc * (activeMsgProj K d ε
            (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces
              ⟨x.castSucc.val, by omega⟩)).2 = g x.castSucc := by
        intro x
        rw [canonicalDistinctMultiMsg_msgProj_lt nonces ⟨x.castSucc.val, by omega⟩ (by simp)]
        simp
      have hlast_eq :
          g (Fin.last d) * (activeMsgProj K d ε
            (activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces
              ⟨(Fin.last d).val, by omega⟩)).2 = g (Fin.last d) * 3 := by
        rw [hlast_idx, canonicalDistinctMultiMsg_msgProj_eq_d hd hn nonces]
      simp only [hcast_eq, hlast_eq] at hsnd
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)] at hsnd
      · linear_combination hsnd
      · intro b _ hb; exact hval_j b hb
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlast0 : g (Fin.last d) = 0 := by
      have hfac : 2 * g (Fin.last d) = 0 := by linear_combination hnormeq - h0eq
      exact (mul_eq_zero.mp hfac).resolve_left h2
    have hzero0 : g (⟨0, hd⟩ : Fin d).castSucc = 0 := by
      linear_combination h0eq - hlast0
    intro i
    refine Fin.lastCases hlast0 (fun j ↦ ?_) i
    by_cases hj : j = ⟨0, hd⟩
    · subst hj; exact hzero0
    · exact hval_j j hj

/-- For any `k ≤ d + 1` with `k ≤ n`, the first `k` ciphertext differences of
`canonicalDistinctMultiMsg` are linearly independent over `K` for every secret key and every
nonce sequence. -/
theorem canonicalDistinctMultiMsg_diffs_linearIndependent_of_le {K : Type*} [Field K]
    [NeZero (2 : K)] {d c ε n k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d + 1) (hn : k ≤ n)
    (key : SecretKey K d c ε) (nonces : Fin (n + 1) → Fin ε → K) :
    LinearIndependent K
      (firstDiffs (encryptMultiDet key (canonicalDistinctMultiMsg K d (n + 1)) nonces) hn) := by
  have hli := canonicalDistinctMultiMsg_msgProj_linearIndependent (K := K) hd hk hn nonces
  have hact : LinearIndependent K (fun i : Fin k ↦
      activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) nonces ⟨i.val, by omega⟩) :=
    hli.of_comp (activeMsgProj K d ε)
  exact (linearIndependent_ciphertextDiffs_iff key (canonicalDistinctMultiMsg K d (n + 1))
    nonces (fun i : Fin k ↦ ⟨i.val, by omega⟩)).mpr hact

/-- **Deterministic success of Algorithm 1 on `b = 1` when `2 * ε ≤ d`**:
Algorithm 1 outputs `1` (`true`) with certainty on `canonicalDistinctMultiMsg` for EVERY secret
key and EVERY nonce tuple (covering `d ∈ {16, 32, 64, 128, 100}` at `ε = 5` in Section 4). -/
theorem algorithm1_canonicalDistinctMultiMsg_of_two_mul_le {K : Type*} [Field K] [NeZero (2 : K)]
    {d c ε n : ℕ} (hd : 1 ≤ d) (hε : 1 ≤ ε) (h2ε : 2 * ε ≤ d) (h3 : 3 * ε ≤ n)
    (key : SecretKey K d c ε) (nonces : Fin (n + 1) → Fin ε → K) :
    algorithm1 (encryptMultiDet key (canonicalDistinctMultiMsg K d (n + 1)) nonces) h3 = true := by
  have hli := canonicalDistinctMultiMsg_diffs_linearIndependent_of_le (K := K) (k := 2 * ε + 1)
    hd (by omega) (by omega) key nonces
  exact algorithm1_eq_true_of_linearIndependent _ hε h3 hli

end CanonicalDistinctMessages

section RankAttack

variable {K : Type*} [Field K] {d c ε n : ℕ}

/-- **Generalized subspace-rank distinguisher**: outputs `false` (`0`) if the ciphertext
differences span a subspace of dimension `≤ ε`, and `true` (`1`) otherwise. This directly realizes
the subspace-membership idea of `main.tex:146` and succeeds for ALL positive `d, ε ≥ 1` (including
the `d < ε` regime where Algorithm 1's `in_span ≥ ε` threshold fails). -/
noncomputable def rankAttack (ct : Fin (n + 1) → Fin (eta d c ε) → K) : Bool :=
  decide (ε < Module.finrank K ↥(Submodule.span K (Set.range (ciphertextDiffs ct))))

/-- Key-invariance of `rankAttack`: for fixed messages and nonces, `rankAttack` outputs the same
bit under any two secret keys `key₁, key₂`. -/
theorem rankAttack_encryptMultiDet_key_indep (key₁ key₂ : SecretKey K d c ε)
    (msgs : Fin (n + 1) → Fin d → K) (nonces : Fin (n + 1) → Fin ε → K) :
    rankAttack (encryptMultiDet key₁ msgs nonces) =
      rankAttack (encryptMultiDet key₂ msgs nonces) := by
  have h1 := finrank_span_ciphertextDiffs_eq key₁ msgs nonces id
  have h2 := finrank_span_ciphertextDiffs_eq key₂ msgs nonces id
  simp only [rankAttack]
  change decide (ε < Module.finrank K ↥(Submodule.span K (Set.range fun r ↦
      ciphertextDiffs (encryptMultiDet key₁ msgs nonces) (id r)))) =
    decide (ε < Module.finrank K ↥(Submodule.span K (Set.range fun r ↦
      ciphertextDiffs (encryptMultiDet key₂ msgs nonces) (id r))))
  rw [h1, h2]

/-- On the all-zero multi-message `a`, `rankAttack` outputs `0` (`false`) deterministically for
every secret key and every nonce tuple. -/
theorem rankAttack_zeroMultiMessage (key : SecretKey K d c ε)
    (nonces : Fin (n + 1) → Fin ε → K) :
    rankAttack (encryptMultiDet key (zeroMultiMessage K d (n + 1)) nonces) = false := by
  simp only [rankAttack, decide_eq_false_iff_not, not_lt]
  have hle : Submodule.span K
      (Set.range (ciphertextDiffs (encryptMultiDet key (zeroMultiMessage K d (n + 1)) nonces))) ≤
      nonceSubspace key.M := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact encryptDet_sub_same_msg_mem_nonceSubspace key 0 _ _
  simpa [finrank_nonceSubspace] using Submodule.finrank_mono hle

/-- If the first `ε + 1` differences are linearly independent, `rankAttack` outputs `1` (`true`). -/
theorem rankAttack_eq_true_of_linearIndependent (ct : Fin (n + 1) → Fin (eta d c ε) → K)
    (hn : ε + 1 ≤ n) (hli : LinearIndependent K (firstDiffs ct hn)) :
    rankAttack ct = true := by
  simp only [rankAttack, decide_eq_true_eq]
  have hsub : Submodule.span K (Set.range (firstDiffs ct hn)) ≤
      Submodule.span K (Set.range (ciphertextDiffs ct)) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  have hcard : Module.finrank K ↥(Submodule.span K (Set.range (firstDiffs ct hn))) = ε + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hmon := Submodule.finrank_mono hsub
  omega

/-- Whenever `ε ≤ d`, `rankAttack` outputs `1` (`true`) deterministically on
`canonicalDistinctMultiMsg` for every secret key and every nonce tuple. -/
theorem rankAttack_canonicalDistinctMultiMsg_of_le [NeZero (2 : K)]
    (hd : 1 ≤ d) (hε : ε ≤ d) (hn : ε + 1 ≤ n)
    (key : SecretKey K d c ε) (nonces : Fin (n + 1) → Fin ε → K) :
    rankAttack (encryptMultiDet key (canonicalDistinctMultiMsg K d (n + 1)) nonces) = true := by
  have hli := canonicalDistinctMultiMsg_diffs_linearIndependent_of_le (K := K) (k := ε + 1)
    hd (by omega) hn key nonces
  exact rankAttack_eq_true_of_linearIndependent _ hn hli

end RankAttack

section FormalizationNoteWitnesses

/-- **Formalization note witness (`main.tex:199` vs `main.tex:249`)**:
for `d = 1, c = 1, ε = 1, n = 3`, choosing nonces `z_0 = z_1 = 0` and `z_2 = 1` on the all-zero
multi-message yields `in_span_cnt = ε = 1`. Thus Algorithm 1's `in_span_cnt ≥ ε` (`main.tex:249`)
correctly returns `false` (`0`), whereas the strict inequality `in_span > ε` in prose
(`main.tex:199`) fails on this valid zero-message encryption. -/
theorem algorithm1_zeroMultiMessage_inSpan_eq_eps_counterexample :
    ∃ (key : SecretKey ℝ 1 1 1) (nonces : Fin 4 → Fin 1 → ℝ),
      (algorithm1State (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
        (by decide : 3 * 1 ≤ 3)).inSpan = 1 ∧
      algorithm1 (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
        (by decide : 3 * 1 ≤ 3) = false := by
  let key : SecretKey ℝ 1 1 1 := ⟨0, 1, 0⟩
  let nonces : Fin 4 → Fin 1 → ℝ := fun i _ ↦ if i.val ≤ 1 then 0 else 1
  refine ⟨key, nonces, ?_, algorithm1_zeroMultiMessage key nonces (by decide)⟩
  have hsum := algorithm1State_inSpan_add_notInSpan
    (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces) (by decide : 3 * 1 ≤ 3)
  have hnot := algorithm1State_notInSpan_eq_finrank_sub
    (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces) (by decide : 3 * 1 ≤ 3)
  have h0 : Module.finrank ℝ ↥(Submodule.span ℝ
      (Set.range (firstDiffs (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
        (by decide : 1 ≤ 3)))) = 0 := by
    have hbot : Submodule.span ℝ
        (Set.range (firstDiffs (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
          (by decide : 1 ≤ 3))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change encryptDet key 0 (nonces 1) - encryptDet key 0 (nonces 0) = 0
      have hEq : nonces 1 = nonces 0 := by ext t; simp [nonces]
      rw [hEq, sub_self]
    rw [hbot, finrank_bot]
  have h1 : Module.finrank ℝ ↥(Submodule.span ℝ
      (Set.range (firstDiffs (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
        (by decide : 3 * 1 ≤ 3)))) = 1 := by
    have hle : Submodule.span ℝ
        (Set.range (firstDiffs (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
          (by decide : 3 * 1 ≤ 3))) ≤ nonceSubspace key.M := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact encryptDet_sub_same_msg_mem_nonceSubspace key 0 _ _
    have hupper : Module.finrank ℝ ↥(Submodule.span ℝ
        (Set.range (firstDiffs (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
          (by decide : 3 * 1 ≤ 3)))) ≤ 1 := by
      simpa [finrank_nonceSubspace] using Submodule.finrank_mono hle
    have hpos : 0 < Module.finrank ℝ ↥(Submodule.span ℝ
        (Set.range (firstDiffs (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
          (by decide : 3 * 1 ≤ 3)))) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨firstDiffs (encryptMultiDet key (zeroMultiMessage ℝ 1 4) nonces)
        (by decide : 3 * 1 ≤ 3) ⟨1, by decide⟩,
        Submodule.subset_span ⟨⟨1, by decide⟩, rfl⟩⟩, ?_⟩
      intro hzero
      have hcoord := congrFun (congrArg Subtype.val hzero) (nonceIdx 1 1 1 0)
      change (encryptDet key 0 (nonces 2) - encryptDet key 0 (nonces 1)) (nonceIdx 1 1 1 0) = 0
        at hcoord
      rw [encryptDet_sub_same_msg] at hcoord
      simp [key, nonces] at hcoord
    omega
  omega

/-- **Formalization note witness (`d < ε` boundary for Algorithm 1)**:
for `d = 1, c = 1, ε = 2, n = 6` (where `d < ε` and `3ε = 6 ≤ n`), Algorithm 1 returns `false`
(`0`) even on the pairwise-distinct multi-message `canonicalDistinctMultiMsg` whenever the initial
`ε = 2` ciphertext differences are linearly independent. -/
theorem algorithm1_lt_counterexample :
    ∃ (key : SecretKey ℝ 1 1 2) (nonces : Fin 7 → Fin 2 → ℝ),
      algorithm1 (encryptMultiDet key (canonicalDistinctMultiMsg ℝ 1 7) nonces)
        (by decide : 3 * 2 ≤ 6) = false := by
  let key : SecretKey ℝ 1 1 2 := ⟨0, 1, 0⟩
  let nonces : Fin 7 → Fin 2 → ℝ := fun i t ↦
    if i.val = 1 ∧ t.val = 0 then 1
    else if i.val = 2 ∧ t.val = 1 then 1
    else 0
  refine ⟨key, nonces, algorithm1_eq_false_of_lt key (canonicalDistinctMultiMsg ℝ 1 7) nonces
    (by decide : 1 < 2) (by decide : 3 * 2 ≤ 6) ?_⟩
  change LinearIndependent ℝ (fun r : Fin 2 ↦
    ciphertextDiffs (encryptMultiDet key (canonicalDistinctMultiMsg ℝ 1 7) nonces)
      ⟨r.val, by omega⟩)
  rw [linearIndependent_ciphertextDiffs_iff key (canonicalDistinctMultiMsg ℝ 1 7) nonces
    (fun i : Fin 2 ↦ ⟨i.val, by omega⟩)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : (∑ i : Fin 2, g i •
      activeDiffs (canonicalDistinctMultiMsg ℝ 1 7) nonces ⟨i.val, by omega⟩).2.2 0 = 0 := by
    have := congrArg (fun v : ActiveVec ℝ 1 2 ↦ v.2.2 0) hg
    simpa [Finset.sum_apply] using this
  have h2 : (∑ i : Fin 2, g i •
      activeDiffs (canonicalDistinctMultiMsg ℝ 1 7) nonces ⟨i.val, by omega⟩).2.2 1 = 0 := by
    have := congrArg (fun v : ActiveVec ℝ 1 2 ↦ v.2.2 1) hg
    simpa [Finset.sum_apply] using this
  rw [Fin.sum_univ_two] at h1 h2
  simp only [activeDiffs, Prod.snd_add, Prod.smul_snd, diffActive_nonce, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nonces, Fin.val_succ, Fin.val_castSucc,
    Fin.val_zero, Fin.val_one] at h1 h2
  norm_num at h1 h2
  have hg1 : g 1 = 0 := by linarith
  have hg0 : g 0 = 0 := by linarith
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

end FormalizationNoteWitnesses

end Papers.arxiv_2403_09080
