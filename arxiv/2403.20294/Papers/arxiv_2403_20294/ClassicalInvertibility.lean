module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Poe, Enrique Mallada, Rene Vidal,
   "Invertibility of Discrete-Time Linear Systems with Sparse Inputs", arXiv:2403.20294,
   https://arxiv.org/abs/2403.20294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2403_20294.Defs
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Classical Characterizations of Left Invertibility for Linear Systems

This module establishes the classical four-way equivalence characterizing left invertibility of
discrete-time linear time-invariant systems `Σ = (A, B, C, D)` via geometric invariant subspaces,
finite-horizon Markov response matrix rank increments, and the Rosenbrock system matrix pencil in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_20294.LinearSystem.weaklyUnobsHorizon`: finite-horizon weakly unobservable
  subspace `O_k⁻¹(\mathrm{im}\, Γ_k)` stabilizing to `weaklyUnobsSubspace` in at most `n` steps.
* `Papers.arxiv_2403_20294.LinearSystem.isLeftInvertible_iff_geom`: geometric characterization
  `V(m) ⊓ T(m) = ⊥ ∧ \ker [B; D] = ⊥`.
* `Papers.arxiv_2403_20294.LinearSystem.isLeftInvertible_iff_exists_rank_sub` and
  `isLeftInvertible_iff_exists_rank_succ_sub`: finite-horizon rank-increment characterizations
  `∃ N > 0, \mathrm{rank}\, Γ_N - \mathrm{rank}\, Γ_{N - 1} = m`.
* `Papers.arxiv_2403_20294.LinearSystem.isLeftInvertible_iff_exists_rosenbrock_rank`: spectral
  Rosenbrock pencil characterization `∃ z : ℂ, \mathrm{rank}\, R(z) = n + m`.
* `Papers.arxiv_2403_20294.LinearSystem.isLeftInvertible_tfae`: full `List.TFAE` equivalence of
  the four classical left-invertibility conditions.
* `Papers.arxiv_2403_20294.LinearSystem.not_isLeftInvertible_of_lt`: classical non-invertibility
  when fewer measurements than inputs are available (`p < m`).

## Source correspondence

* Section II.B, Theorem 1 (`\label{thm:leftinvlinear}`, `cdc2024_kpoe_sparse-inversion.tex`,
  lines 183–196): `isLeftInvertible_tfae`, `isLeftInvertible_iff_geom`,
  `isLeftInvertible_iff_exists_rank_sub`, `isLeftInvertible_iff_exists_rosenbrock_rank`.
* Section IV (`cdc2024_kpoe_sparse-inversion.tex`, line 518): `not_isLeftInvertible_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_20294

open scoped Matrix Polynomial

namespace LinearSystem

variable {n m p : ℕ}

/-! ### Controlled invariance of `weaklyUnobsSubspace` and one-step reachability -/

private theorem seqShift_infResponse (sys : LinearSystem n m p) (x : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    seqShift (sys.infResponse x u) =
      sys.infResponse (sys.A *ᵥ x + sys.B *ᵥ u 0) (seqShift u) := by
  have hshift := sys.iterate_seqShift_infResponse x u 1
  have h1 : sys.A ^ 1 *ᵥ x + sys.ctrbMatrix 1 *ᵥ flattenTuple (seqSlice u 0 1) =
      sys.A *ᵥ x + sys.B *ᵥ u 0 := by
    rw [pow_one, sys.ctrbMatrix_succ_mulVec_seqSlice u 0 0]
    have hz : sys.ctrbMatrix 0 *ᵥ flattenTuple (seqSlice u 0 0) = 0 := by
      ext i; simp [Matrix.mulVec, dotProduct]
    simp [hz]
  change seqShift (sys.infResponse x u) =
    sys.infResponse (sys.A ^ 1 *ᵥ x + sys.ctrbMatrix 1 *ᵥ flattenTuple (seqSlice u 0 1))
      (seqShift u) at hshift
  rwa [h1] at hshift

/-- Every state in `weaklyUnobsSubspace` admits a one-step output-nulling input keeping the next
state in `weaklyUnobsSubspace`. -/
theorem exists_step_of_mem_weaklyUnobsSubspace (sys : LinearSystem n m p) {x : Fin n → ℝ}
    (hx : x ∈ sys.weaklyUnobsSubspace) :
    ∃ u₀ : Fin m → ℝ,
      sys.C *ᵥ x + sys.D *ᵥ u₀ = 0 ∧ sys.A *ᵥ x + sys.B *ᵥ u₀ ∈ sys.weaklyUnobsSubspace := by
  obtain ⟨u, hu⟩ := (sys.mem_weaklyUnobsSubspace_iff).mp hx
  refine ⟨u 0, by simpa using congrFun hu 0, ⟨seqShift u, ?_⟩⟩
  rw [← sys.seqShift_infResponse x u, hu, seqShift_zero]

/-- One-step prepending closure for `weaklyUnobsSubspace`. -/
theorem mem_weaklyUnobsSubspace_of_step (sys : LinearSystem n m p) {x : Fin n → ℝ}
    {u₀ : Fin m → ℝ} (hCD : sys.C *ᵥ x + sys.D *ᵥ u₀ = 0)
    (hAB : sys.A *ᵥ x + sys.B *ᵥ u₀ ∈ sys.weaklyUnobsSubspace) :
    x ∈ sys.weaklyUnobsSubspace := by
  obtain ⟨u', hu'⟩ := (sys.mem_weaklyUnobsSubspace_iff).mp hAB
  let u : ℕ → Fin m → ℝ := fun k ↦ match k with
    | 0 => u₀
    | k + 1 => u' k
  have hseq : seqShift u = u' := by ext t; rfl
  refine ⟨u, ?_⟩
  ext k j
  cases k with
  | zero => simpa [u] using congrFun hCD j
  | succ k =>
    have hk := congrFun (sys.seqShift_infResponse x u) k
    simp only [seqShift_apply, u, hseq, hu', Pi.zero_apply] at hk
    exact congrFun hk j

/-- Bellman fixed-point characterization of `weaklyUnobsSubspace`. -/
theorem mem_weaklyUnobsSubspace_iff_step (sys : LinearSystem n m p) {x : Fin n → ℝ} :
    x ∈ sys.weaklyUnobsSubspace ↔
      ∃ u₀ : Fin m → ℝ,
        sys.C *ᵥ x + sys.D *ᵥ u₀ = 0 ∧ sys.A *ᵥ x + sys.B *ᵥ u₀ ∈ sys.weaklyUnobsSubspace :=
  ⟨sys.exists_step_of_mem_weaklyUnobsSubspace, fun ⟨_, hCD, hAB⟩ ↦
    sys.mem_weaklyUnobsSubspace_of_step hCD hAB⟩

/-- Maximality of `weaklyUnobsSubspace` among output-nulling `(A, B)`-controlled-invariant
submodules. -/
theorem le_weaklyUnobsSubspace_of_controlledInvariant (sys : LinearSystem n m p)
    (W : Submodule ℝ (Fin n → ℝ))
    (hW : ∀ x ∈ W, ∃ u₀ : Fin m → ℝ, sys.C *ᵥ x + sys.D *ᵥ u₀ = 0 ∧ sys.A *ᵥ x + sys.B *ᵥ u₀ ∈ W) :
    W ≤ sys.weaklyUnobsSubspace := by
  classical
  let step : W → Fin m → ℝ := fun w ↦ Classical.choose (hW w.1 w.2)
  have hstep_CD : ∀ w : W, sys.C *ᵥ w.1 + sys.D *ᵥ step w = 0 :=
    fun w ↦ (Classical.choose_spec (hW w.1 w.2)).1
  let next : W → W := fun w ↦
    ⟨sys.A *ᵥ w.1 + sys.B *ᵥ step w, (Classical.choose_spec (hW w.1 w.2)).2⟩
  intro x₀ hx₀
  let wSeq : ℕ → W := fun k ↦ next^[k] ⟨x₀, hx₀⟩
  let u : ℕ → Fin m → ℝ := fun k ↦ step (wSeq k)
  have htraj : ∀ k : ℕ, sys.stateTraj x₀ u k = (wSeq k).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [stateTraj_succ, ih, wSeq, Function.iterate_succ_apply']
      rfl
  refine ⟨u, ?_⟩
  ext k j
  simpa [infResponse_apply, htraj k, u] using congrFun (hstep_CD (wSeq k)) j

/-- Any input `u₀` in `ker D` drives `0` in one step to `B u₀ ∈ stronglyReachSubspace`. -/
theorem mulVec_B_mem_stronglyReachSubspace (sys : LinearSystem n m p) {u₀ : Fin m → ℝ}
    (hD : sys.D *ᵥ u₀ = 0) : sys.B *ᵥ u₀ ∈ sys.stronglyReachSubspace := by
  refine ⟨fun _ ↦ u₀, 1, ?_, ?_⟩
  · ext ⟨q, j⟩
    have hmul : (sys.respMatrix 1 *ᵥ flattenTuple (seqSlice (fun _ ↦ u₀) 0 1)) (q, j) =
        (sys.D *ᵥ u₀) j := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hmul, hD]; rfl
  · rw [sys.ctrbMatrix_succ_mulVec_seqSlice (fun _ ↦ u₀) 0 0]
    have hz : sys.ctrbMatrix 0 *ᵥ flattenTuple (seqSlice (fun _ ↦ u₀) 0 0) = 0 := by
      ext i; simp [Matrix.mulVec, dotProduct]
    simp [hz]

/-- Kernel membership for the stacked matrix `[B; D]`. -/
theorem mem_ker_fromRows_B_D_iff (sys : LinearSystem n m p) {u₀ : Fin m → ℝ} :
    u₀ ∈ LinearMap.ker (Matrix.fromRows sys.B sys.D).mulVecLin ↔
      sys.B *ᵥ u₀ = 0 ∧ sys.D *ᵥ u₀ = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
  · rintro ⟨hB, hD⟩
    ext (i | j) <;> simp [hB, hD]

/-! ### Geometric characterization of classical left invertibility -/

/-- Classical left invertibility holds if and only if no nonzero input in `ker D` maps under `B`
into `weaklyUnobsSubspace`. -/
theorem isLeftInvertible_iff_ker_D_inf_comap_B_weaklyUnobsSubspace
    (sys : LinearSystem n m p) :
    sys.IsLeftInvertible ↔
      ∀ u₀ : Fin m → ℝ, sys.D *ᵥ u₀ = 0 → sys.B *ᵥ u₀ ∈ sys.weaklyUnobsSubspace → u₀ = 0 := by
  rw [sys.isLeftInvertible_iff_eq_zero]
  constructor
  · intro hinv u₀ hD ⟨u', hu'⟩
    let u : ℕ → Fin m → ℝ := fun k ↦ match k with
      | 0 => u₀
      | k + 1 => u' k
    have hseq : seqShift u = u' := by ext t; rfl
    have hu0 : sys.zeroResponse u = 0 := by
      ext k j
      cases k with
      | zero => simpa [u] using congrFun hD j
      | succ k =>
        have hsh := congrFun (sys.seqShift_zeroResponse u) k
        simp only [seqShift_apply, u] at hsh
        rw [hseq, hu'] at hsh
        exact congrFun hsh j
    exact congrFun (hinv u hu0) 0
  · intro hstep
    have hhead : ∀ v : ℕ → Fin m → ℝ, sys.zeroResponse v = 0 → v 0 = 0 := by
      intro v hv
      have hD : sys.D *ᵥ v 0 = 0 := by
        simpa using congrFun hv 0
      have hB : sys.B *ᵥ v 0 ∈ sys.weaklyUnobsSubspace := by
        refine ⟨seqShift v, ?_⟩
        rw [← sys.seqShift_zeroResponse v, hv, seqShift_zero]
      exact hstep (v 0) hD hB
    intro u hu
    ext k l
    have hk : ∀ t : ℕ, ∀ v : ℕ → Fin m → ℝ, sys.zeroResponse v = 0 → v t = 0 := by
      intro t
      induction t with
      | zero => exact hhead
      | succ t ih =>
        intro v hv
        have hv0 : v 0 = 0 := hhead v hv
        have hsh : sys.zeroResponse (seqShift v) = 0 := by
          rw [sys.zeroResponse_def, ← Matrix.mulVec_zero sys.B, ← hv0,
            ← sys.seqShift_zeroResponse v, hv, seqShift_zero]
        simpa using ih (seqShift v) hsh
    exact congrFun (hk k u hu) l

/-- Geometric characterization of left invertibility: `Σ` is left invertible if and only if
`V(m) ⊓ T(m) = ⊥` and `ker [B; D] = ⊥`. -/
theorem isLeftInvertible_iff_geom (sys : LinearSystem n m p) :
    sys.IsLeftInvertible ↔
      sys.weaklyUnobsSubspace ⊓ sys.stronglyReachSubspace = ⊥ ∧
        LinearMap.ker (Matrix.fromRows sys.B sys.D).mulVecLin = ⊥ := by
  constructor
  · intro hinv
    have hstep := (sys.isLeftInvertible_iff_ker_D_inf_comap_B_weaklyUnobsSubspace).mp hinv
    have hinv0 := (sys.isLeftInvertible_iff_eq_zero).mp hinv
    refine ⟨eq_bot_iff.mpr ?_, eq_bot_iff.mpr ?_⟩
    · rintro x ⟨⟨u₂, hu₂⟩, ⟨u₁, N, hresp₁, hctrb₁⟩⟩
      let u : ℕ → Fin m → ℝ := fun t ↦ if t < N then u₁ t else u₂ (t - N)
      have hslice : seqSlice u 0 N = seqSlice u₁ 0 N := by
        ext i; simp [u, i.isLt]
      have hshift : seqShift^[N] u = u₂ := by
        ext t
        have hlt : ¬ t + N < N := by omega
        simp [u, hlt]
      have hzero : sys.zeroResponse u = 0 := by
        ext t j
        by_cases ht : t < N
        · have hwin := sys.flattenTuple_seqSlice_infResponse 0 u 0 N
          rw [stateTraj_zero, Matrix.mulVec_zero, zero_add, hslice, hresp₁] at hwin
          simpa [ ← sys.zeroResponse_def] using congrFun hwin (⟨t, ht⟩, j)
        · have hge : N ≤ t := Nat.le_of_not_lt ht
          have htail := congrFun (sys.iterate_seqShift_infResponse 0 u N) (t - N)
          rw [Matrix.mulVec_zero, zero_add, hslice, hctrb₁, hshift, hu₂] at htail
          have hidx : t - N + N = t := Nat.sub_add_cancel hge
          rw [iterate_seqShift_apply, hidx, ← sys.zeroResponse_def] at htail
          exact congrFun htail j
      have hu_eq : u = 0 := hinv0 u hzero
      have hslice0 : seqSlice u₁ 0 N = 0 := by rw [← hslice, hu_eq, seqSlice_zero]
      rw [← hctrb₁, hslice0, flattenTuple_zero, Matrix.mulVec_zero]
      rfl
    · intro u₀ hu₀
      obtain ⟨hB, hD⟩ := (sys.mem_ker_fromRows_B_D_iff).mp hu₀
      exact hstep u₀ hD (hB.symm ▸ sys.weaklyUnobsSubspace.zero_mem)
  · rintro ⟨hVT, hBD⟩
    rw [sys.isLeftInvertible_iff_ker_D_inf_comap_B_weaklyUnobsSubspace]
    intro u₀ hD hBV
    have hBT : sys.B *ᵥ u₀ ∈ sys.stronglyReachSubspace :=
      sys.mulVec_B_mem_stronglyReachSubspace hD
    have hB0 : sys.B *ᵥ u₀ = 0 := by
      have hmem : sys.B *ᵥ u₀ ∈ sys.weaklyUnobsSubspace ⊓ sys.stronglyReachSubspace :=
        ⟨hBV, hBT⟩
      rwa [hVT, Submodule.mem_bot] at hmem
    have hker : u₀ ∈ LinearMap.ker (Matrix.fromRows sys.B sys.D).mulVecLin :=
      (sys.mem_ker_fromRows_B_D_iff).mpr ⟨hB0, hD⟩
    rwa [hBD, Submodule.mem_bot] at hker

/-! ### Finite-horizon weakly unobservable subspaces and rank characterization -/

/-- Finite-horizon weakly unobservable subspace `V_k = O_k⁻¹(\mathrm{im}\, Γ_k)`. -/
noncomputable def weaklyUnobsHorizon (sys : LinearSystem n m p) (k : ℕ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.comap (sys.obsMatrix k).mulVecLin (LinearMap.range (sys.respMatrix k).mulVecLin)

/-- Unfolding equation for `weaklyUnobsHorizon`. -/
theorem weaklyUnobsHorizon_def (sys : LinearSystem n m p) (k : ℕ) :
    sys.weaklyUnobsHorizon k =
      Submodule.comap (sys.obsMatrix k).mulVecLin (LinearMap.range (sys.respMatrix k).mulVecLin) :=
  rfl

/-- Membership characterization for `weaklyUnobsHorizon`. -/
@[simp, grind =] theorem mem_weaklyUnobsHorizon_iff (sys : LinearSystem n m p) (k : ℕ)
    {x : Fin n → ℝ} :
    x ∈ sys.weaklyUnobsHorizon k ↔
      sys.obsMatrix k *ᵥ x ∈ LinearMap.range (sys.respMatrix k).mulVecLin := Iff.rfl

/-- Trajectory characterization of `weaklyUnobsHorizon k`: states admitting an input sequence whose
first `k` output measurements vanish. -/
theorem mem_weaklyUnobsHorizon_iff_exists_input (sys : LinearSystem n m p) (k : ℕ)
    {x : Fin n → ℝ} :
    x ∈ sys.weaklyUnobsHorizon k ↔
      ∃ u : ℕ → Fin m → ℝ, ∀ t < k, sys.infResponse x u t = 0 := by
  rw [sys.mem_weaklyUnobsHorizon_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    rw [Matrix.mulVecLin_apply] at hw
    let u : ℕ → Fin m → ℝ := fun t ↦ if ht : t < k then fun l ↦ -w (⟨t, ht⟩, l) else 0
    refine ⟨u, fun t ht ↦ ?_⟩
    have hslice : flattenTuple (seqSlice u 0 k) = -w := by
      ext ⟨i, l⟩; simp [u, i.isLt]
    have hwin := sys.flattenTuple_seqSlice_infResponse x u 0 k
    rw [stateTraj_zero, hslice, Matrix.mulVec_neg, hw, add_neg_cancel] at hwin
    ext j
    simpa using congrFun hwin (⟨t, ht⟩, j)
  · rintro ⟨u, hu⟩
    refine ⟨-flattenTuple (seqSlice u 0 k), ?_⟩
    have hwin := sys.flattenTuple_seqSlice_infResponse x u 0 k
    have hzero : flattenTuple (seqSlice (sys.infResponse x u) 0 k) = 0 := by
      ext ⟨i, j⟩
      simpa using congrFun (hu i i.isLt) j
    rw [hzero, stateTraj_zero] at hwin
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hwin.symm)

/-- At horizon `0`, `weaklyUnobsHorizon 0` is the entire state space `⊤`. -/
@[simp] theorem weaklyUnobsHorizon_zero (sys : LinearSystem n m p) :
    sys.weaklyUnobsHorizon 0 = ⊤ := by
  ext x
  simp [sys.mem_weaklyUnobsHorizon_iff_exists_input]

/-- One-step Bellman recursion for `weaklyUnobsHorizon (k + 1)`. -/
theorem weaklyUnobsHorizon_succ_iff (sys : LinearSystem n m p) (k : ℕ) {x : Fin n → ℝ} :
    x ∈ sys.weaklyUnobsHorizon (k + 1) ↔
      ∃ u₀ : Fin m → ℝ,
        sys.C *ᵥ x + sys.D *ᵥ u₀ = 0 ∧
          sys.A *ᵥ x + sys.B *ᵥ u₀ ∈ sys.weaklyUnobsHorizon k := by
  simp only [sys.mem_weaklyUnobsHorizon_iff_exists_input]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u 0, by simpa using hu 0 (Nat.zero_lt_succ k), ⟨seqShift u, fun t ht ↦ ?_⟩⟩
    rw [← congrFun (sys.seqShift_infResponse x u) t, seqShift_apply]
    exact hu (t + 1) (Nat.succ_lt_succ ht)
  · rintro ⟨u₀, hCD, u', hu'⟩
    let u : ℕ → Fin m → ℝ := fun t ↦ match t with
      | 0 => u₀
      | t + 1 => u' t
    have hseq : seqShift u = u' := by ext r; rfl
    refine ⟨u, fun t ht ↦ ?_⟩
    cases t with
    | zero => simpa [u] using hCD
    | succ t =>
      have hk := congrFun (sys.seqShift_infResponse x u) t
      simp only [seqShift_apply, u, hseq] at hk
      exact hk.trans (hu' t (Nat.lt_of_succ_lt_succ ht))

/-- The finite-horizon subspaces `weaklyUnobsHorizon k` form an antitone chain. -/
theorem weaklyUnobsHorizon_antitone (sys : LinearSystem n m p) :
    Antitone sys.weaklyUnobsHorizon := by
  intro k₁ k₂ hk x hx
  rw [sys.mem_weaklyUnobsHorizon_iff_exists_input] at hx ⊢
  obtain ⟨u, hu⟩ := hx
  exact ⟨u, fun t ht ↦ hu t (lt_of_lt_of_le ht hk)⟩

/-- `weaklyUnobsSubspace` is contained in `weaklyUnobsHorizon k` for every `k`. -/
theorem weaklyUnobsSubspace_le_weaklyUnobsHorizon (sys : LinearSystem n m p) (k : ℕ) :
    sys.weaklyUnobsSubspace ≤ sys.weaklyUnobsHorizon k := by
  intro x hx
  obtain ⟨u, hu⟩ := (sys.mem_weaklyUnobsSubspace_iff).mp hx
  exact (sys.mem_weaklyUnobsHorizon_iff_exists_input k).mpr ⟨u, fun t _ ↦ congrFun hu t⟩

/-- The finite-horizon chain `weaklyUnobsHorizon k` stabilizes to `weaklyUnobsSubspace` in at most
`n` steps. -/
theorem exists_weaklyUnobsHorizon_eq_weaklyUnobsSubspace (sys : LinearSystem n m p) :
    ∃ N₀ ≤ n, ∀ k ≥ N₀, sys.weaklyUnobsHorizon k = sys.weaklyUnobsSubspace := by
  have hexists_eq : ∃ N₀ ≤ n, sys.weaklyUnobsHorizon (N₀ + 1) = sys.weaklyUnobsHorizon N₀ := by
    by_contra hno
    push Not at hno
    have hlt : ∀ j ≤ n,
        Module.finrank ℝ (sys.weaklyUnobsHorizon (j + 1)) <
          Module.finrank ℝ (sys.weaklyUnobsHorizon j) := by
      intro j hj
      exact Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (sys.weaklyUnobsHorizon_antitone (Nat.le_succ j)) (hno j hj))
    have hbound : ∀ j ≤ n + 1, Module.finrank ℝ (sys.weaklyUnobsHorizon j) + j ≤ n := by
      intro j hj
      induction j with
      | zero =>
        have h0 : Module.finrank ℝ (sys.weaklyUnobsHorizon 0) ≤ Module.finrank ℝ (Fin n → ℝ) :=
          Submodule.finrank_le _
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h0
        omega
      | succ j ih =>
        have hj_le : j ≤ n := by omega
        have hstep := hlt j hj_le
        have hprev := ih (by omega)
        omega
    have hbad := hbound (n + 1) le_rfl
    omega
  obtain ⟨N₀, hN₀, hstab⟩ := hexists_eq
  have hle_V : sys.weaklyUnobsHorizon N₀ ≤ sys.weaklyUnobsSubspace := by
    refine sys.le_weaklyUnobsSubspace_of_controlledInvariant (sys.weaklyUnobsHorizon N₀) ?_
    intro x hx
    rw [← hstab, sys.weaklyUnobsHorizon_succ_iff] at hx
    exact hx
  refine ⟨N₀, hN₀, fun k hk ↦ le_antisymm ?_ (sys.weaklyUnobsSubspace_le_weaklyUnobsHorizon k)⟩
  exact (sys.weaklyUnobsHorizon_antitone hk).trans hle_V

/-- Exact rank-nullity step formula relating `(sys.respMatrix (N + 1)).rank` and
`(sys.respMatrix N).rank`. -/
theorem rank_respMatrix_succ_add_finrank (sys : LinearSystem n m p) (N : ℕ) :
    (sys.respMatrix (N + 1)).rank +
        Module.finrank ℝ
          ↥(LinearMap.ker sys.D.mulVecLin ⊓
            Submodule.comap sys.B.mulVecLin (sys.weaklyUnobsHorizon N)) =
      (sys.respMatrix N).rank + m := by
  let M_blk : Matrix (Fin p ⊕ (Fin N × Fin p)) (Fin m ⊕ (Fin N × Fin m)) ℝ :=
    Matrix.fromBlocks sys.D 0 (sys.obsMatrix N * sys.B) (sys.respMatrix N)
  have hrank_eq : (sys.respMatrix (N + 1)).rank = M_blk.rank := by
    dsimp only [M_blk]
    rw [← sys.respMatrix_succ_blocks N, Matrix.rank_submatrix]
  let K₁ := LinearMap.ker M_blk.mulVecLin
  let K₀ := LinearMap.ker (sys.respMatrix N).mulVecLin
  let U := LinearMap.ker sys.D.mulVecLin ⊓
    Submodule.comap sys.B.mulVecLin (sys.weaklyUnobsHorizon N)
  let π₁ : K₁ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v ↦ v.1 ∘ Sum.inl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem_K₁ : ∀ (u₀ : Fin m → ℝ) (w : Fin N × Fin m → ℝ),
      Sum.elim u₀ w ∈ K₁ ↔
        sys.D *ᵥ u₀ = 0 ∧ sys.obsMatrix N *ᵥ (sys.B *ᵥ u₀) + sys.respMatrix N *ᵥ w = 0 := by
    intro u₀ w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    change M_blk *ᵥ Sum.elim u₀ w = 0 ↔ _
    simp only [M_blk, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      exact ⟨funext fun j ↦ congrFun h (Sum.inl j), funext fun q ↦ congrFun h (Sum.inr q)⟩
    · rintro ⟨h1, h2⟩
      ext (j | q)
      · simpa using congrFun h1 j
      · simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply]
        exact congrFun h2 q
  have hrange_π₁ : LinearMap.range π₁ = U := by
    ext u₀
    simp only [LinearMap.mem_range, U, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_comap,
      Matrix.mulVecLin_apply, sys.mem_weaklyUnobsHorizon_iff]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      have hv_split : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (_ | _) <;> rfl
      rw [hv_split, hmem_K₁] at hv
      refine ⟨hv.1, ⟨-(v ∘ Sum.inr), ?_⟩⟩
      rw [Matrix.mulVec_neg]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hv.2)
    · rintro ⟨hD, ⟨w, hw⟩⟩
      have hmem : Sum.elim u₀ (-w) ∈ K₁ := by
        rw [hmem_K₁]
        exact ⟨hD, by rw [Matrix.mulVec_neg, hw, add_neg_cancel]⟩
      exact ⟨⟨Sum.elim u₀ (-w), hmem⟩, rfl⟩
  let kerEquiv : K₀ ≃ₗ[ℝ] LinearMap.ker π₁ :=
    { toFun := fun w ↦
        ⟨⟨Sum.elim (0 : Fin m → ℝ) w.1, (hmem_K₁ 0 w.1).mpr
          ⟨by simp, by
            rw [Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add]
            exact LinearMap.mem_ker.mp w.2⟩⟩,
          rfl⟩
      invFun := fun z ↦
        ⟨z.1.1 ∘ Sum.inr, by
          have hz0 : z.1.1 ∘ Sum.inl = 0 := z.2
          have hz_split : z.1.1 = Sum.elim (0 : Fin m → ℝ) (z.1.1 ∘ Sum.inr) := by
            ext (l | r)
            · exact congrFun hz0 l
            · rfl
          have hmem := ((hmem_K₁ 0 (z.1.1 ∘ Sum.inr)).mp (hz_split ▸ z.1.2)).2
          rw [Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add] at hmem
          exact LinearMap.mem_ker.mpr hmem⟩
      map_add' := fun w₁ w₂ ↦ by
        ext (l | r) <;> simp
      map_smul' := fun c w ↦ by
        ext (l | r) <;> simp
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        have hz0 : z.1.1 ∘ Sum.inl = 0 := z.2
        ext (l | r)
        · exact (congrFun hz0 l).symm
        · rfl }
  have hker_finrank : Module.finrank ℝ K₁ = Module.finrank ℝ U + Module.finrank ℝ K₀ := by
    have hπ := LinearMap.finrank_range_add_finrank_ker π₁
    rw [hrange_π₁, ← kerEquiv.finrank_eq] at hπ
    omega
  have hrn₁ := M_blk.mulVecLin.finrank_range_add_finrank_ker
  have hrn₀ := (sys.respMatrix N).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hrn₁
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrn₀
  change M_blk.rank + Module.finrank ℝ K₁ = m + N * m at hrn₁
  change (sys.respMatrix N).rank + Module.finrank ℝ K₀ = N * m at hrn₀
  change (sys.respMatrix (N + 1)).rank + Module.finrank ℝ U = (sys.respMatrix N).rank + m
  rw [hrank_eq]
  omega

/-- Each step increases the rank of `respMatrix` by at most `m`. -/
theorem rank_respMatrix_succ_sub_le (sys : LinearSystem n m p) (N : ℕ) :
    (sys.respMatrix (N + 1)).rank - (sys.respMatrix N).rank ≤ m := by
  have h := sys.rank_respMatrix_succ_add_finrank N
  omega

/-- `(sys.respMatrix (N + 1)).rank - (sys.respMatrix N).rank = m` holds if and only if no nonzero
input in `ker D` maps under `B` into `weaklyUnobsHorizon N`. -/
theorem rank_respMatrix_succ_sub_eq_iff (sys : LinearSystem n m p) (N : ℕ) :
    (sys.respMatrix (N + 1)).rank - (sys.respMatrix N).rank = m ↔
      ∀ u₀ : Fin m → ℝ, sys.D *ᵥ u₀ = 0 → sys.B *ᵥ u₀ ∈ sys.weaklyUnobsHorizon N → u₀ = 0 := by
  let U := LinearMap.ker sys.D.mulVecLin ⊓
    Submodule.comap sys.B.mulVecLin (sys.weaklyUnobsHorizon N)
  have hadd := sys.rank_respMatrix_succ_add_finrank N
  change (sys.respMatrix (N + 1)).rank + Module.finrank ℝ U = (sys.respMatrix N).rank + m at hadd
  have hle : Module.finrank ℝ U ≤ m := by
    have h1 : Module.finrank ℝ U ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le U
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have hmono := sys.rank_respMatrix_le_succ N
  have hiff_zero : (sys.respMatrix (N + 1)).rank - (sys.respMatrix N).rank = m ↔
      Module.finrank ℝ U = 0 := by omega
  rw [hiff_zero, Submodule.finrank_eq_zero, eq_bot_iff]
  constructor
  · intro hbot u₀ hD hB
    have hmem : u₀ ∈ U := ⟨hD, hB⟩
    exact hbot hmem
  · intro h u₀ hu₀
    exact h u₀ hu₀.1 hu₀.2

/-- Successor-indexed rank-increment characterization of classical left invertibility. -/
theorem isLeftInvertible_iff_exists_rank_succ_sub (sys : LinearSystem n m p) :
    sys.IsLeftInvertible ↔
      ∃ N : ℕ, (sys.respMatrix (N + 1)).rank - (sys.respMatrix N).rank = m := by
  rw [sys.isLeftInvertible_iff_ker_D_inf_comap_B_weaklyUnobsSubspace]
  constructor
  · intro h
    obtain ⟨N₀, _, hstab⟩ := sys.exists_weaklyUnobsHorizon_eq_weaklyUnobsSubspace
    refine ⟨N₀, (sys.rank_respMatrix_succ_sub_eq_iff N₀).mpr ?_⟩
    rw [hstab N₀ le_rfl]
    exact h
  · rintro ⟨N, hN⟩ u₀ hD hBV
    exact (sys.rank_respMatrix_succ_sub_eq_iff N).mp hN u₀ hD
      (sys.weaklyUnobsSubspace_le_weaklyUnobsHorizon N hBV)

/-- Rank-increment characterization of classical left invertibility: `Σ` is left invertible if and
only if `∃ N > 0, (sys.respMatrix N).rank - (sys.respMatrix (N - 1)).rank = m`. -/
theorem isLeftInvertible_iff_exists_rank_sub (sys : LinearSystem n m p) :
    sys.IsLeftInvertible ↔
      ∃ N > 0, (sys.respMatrix N).rank - (sys.respMatrix (N - 1)).rank = m := by
  rw [sys.isLeftInvertible_iff_exists_rank_succ_sub]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N + 1, Nat.succ_pos N, hN⟩
  · rintro ⟨N, hNpos, hN⟩
    refine ⟨N - 1, ?_⟩
    have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
    rwa [hsucc]

/-! ### Spectral Rosenbrock pencil characterization and dimension corollary -/

/-- Column-dimension upper bound `(sys.rosenbrockMatrix z).rank ≤ n + m`. -/
theorem rank_rosenbrockMatrix_le_add_input (sys : LinearSystem n m p) (z : ℂ) :
    (sys.rosenbrockMatrix z).rank ≤ n + m := by
  have h := Matrix.rank_le_card_width (sys.rosenbrockMatrix z)
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h

/-- Row-dimension upper bound `(sys.rosenbrockMatrix z).rank ≤ n + p`. -/
theorem rank_rosenbrockMatrix_le_add_output (sys : LinearSystem n m p) (z : ℂ) :
    (sys.rosenbrockMatrix z).rank ≤ n + p := by
  rw [← Matrix.rank_transpose]
  have h := Matrix.rank_le_card_width (sys.rosenbrockMatrix z)ᵀ
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h

private noncomputable def constPolyVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ[X] :=
  fun i ↦ Polynomial.C (x i)

private theorem constPolyVec_zero {d : ℕ} : constPolyVec (0 : Fin d → ℝ) = 0 := by
  ext i; simp [constPolyVec]

private theorem constPolyVec_add {d : ℕ} (x y : Fin d → ℝ) :
    constPolyVec (x + y) = constPolyVec x + constPolyVec y := by
  ext i; simp [constPolyVec]

private noncomputable def mapPolyC {r d : ℕ} (M : Matrix (Fin r) (Fin d) ℝ) :
    Matrix (Fin r) (Fin d) ℝ[X] :=
  M.map (Polynomial.C : ℝ → ℝ[X])

private theorem mapPolyC_mulVec_constPolyVec {r d : ℕ} (M : Matrix (Fin r) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    mapPolyC M *ᵥ constPolyVec x = constPolyVec (M *ᵥ x) := by
  ext i
  simp [mapPolyC, constPolyVec, Matrix.mulVec, dotProduct, ← map_mul, ← map_sum]

private noncomputable def statePencil (sys : LinearSystem n m p) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  mapPolyC sys.A - (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X])

private noncomputable def rosenbrockPoly (sys : LinearSystem n m p) :
    Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin m) ℝ[X] :=
  Matrix.fromBlocks sys.statePencil (mapPolyC sys.B) (mapPolyC sys.C) (mapPolyC sys.D)

private theorem exists_mem_ne_zero_of_ne_bot {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {S : Submodule R M} (h : S ≠ ⊥) : ∃ x ∈ S, x ≠ 0 := by
  contrapose! h
  exact eq_bot_iff.mpr h

private theorem exists_real_eval_ne_zero {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ r : ℝ, P.eval r ≠ 0 := by
  suffices ∀ (k : ℕ) (Q : ℝ[X]) (s : Finset ℝ),
      Q ≠ 0 → Q.natDegree = k → k < s.card → ∃ r ∈ s, Q.eval r ≠ 0 by
    let s : Finset ℝ := (Finset.range (P.natDegree + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
    have hs : P.natDegree < s.card := by simp [s]
    obtain ⟨r, _, hr⟩ := this P.natDegree P s hP rfl hs
    exact ⟨r, hr⟩
  intro k
  induction k with
  | zero =>
    intro Q s hQ hdeg hs
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hs)
    refine ⟨r, hr, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C]
    intro hc0
    exact hQ (Polynomial.eq_C_of_natDegree_eq_zero hdeg ▸ by simp [hc0])
  | succ k ih =>
    intro Q s hQ hdeg hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hs)
    by_cases heval : Q.eval a ≠ 0
    · exact ⟨a, ha, heval⟩
    · push Not at heval
      obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr heval
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ (by simp [hQ₁, h0])
      have hdeg₁ : Q₁.natDegree = k := by
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ₁_ne
        rw [← hQ₁, hdeg, Polynomial.natDegree_X_sub_C] at hmul
        omega
      have hs' : k < (s.erase a).card := by
        have hcard := Finset.card_erase_of_mem ha
        omega
      obtain ⟨r, hr_mem, hr_ne⟩ := ih Q₁ (s.erase a) hQ₁_ne hdeg₁ hs'
      have hra : r - a ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hr_mem)
      refine ⟨r, Finset.mem_of_mem_erase hr_mem, ?_⟩
      rw [hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_ne_zero hra hr_ne

private theorem ker_rosenbrockRat_ne_bot (sys : LinearSystem n m p)
    (h_lt : ∀ z : ℂ, (sys.rosenbrockMatrix z).rank < n + m) :
    LinearMap.ker
      ((sys.rosenbrockPoly.map (algebraMap ℝ[X] (FractionRing ℝ[X]))).mulVecLin) ≠ ⊥ := by
  classical
  let K := FractionRing ℝ[X]
  let R_rat : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin m) K :=
    sys.rosenbrockPoly.map (algebraMap ℝ[X] K)
  intro hker
  have hrank : R_rat.rank = Fintype.card (Fin n ⊕ Fin m) := by
    have hrn := R_rat.mulVecLin.finrank_range_add_finrank_ker
    have hker0 : Module.finrank K (LinearMap.ker R_rat.mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr hker
    rw [hker0, add_zero, Module.finrank_fintype_fun_eq_card] at hrn
    exact hrn
  have hspan : Submodule.span K (Set.range R_rat.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row R_rat, hrank, Module.finrank_fintype_fun_eq_card]
  obtain ⟨κ, a, hainj, hsp, hli⟩ := exists_linearIndependent' K R_rat.row
  have _ : Finite κ := Finite.of_injective a hainj
  cases nonempty_fintype κ
  let b_rat : Module.Basis κ K ((Fin n ⊕ Fin m) → K) :=
    Module.Basis.mk hli (by rw [hsp, hspan])
  have hcard : Fintype.card (Fin n ⊕ Fin m) = Fintype.card κ := by
    rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b_rat]
  let e₀ : (Fin n ⊕ Fin m) ≃ κ := Fintype.equivOfCardEq hcard
  let e : (Fin n ⊕ Fin m) → (Fin n ⊕ Fin p) := a ∘ e₀
  have hli_sub : LinearIndependent K (R_rat.submatrix e id).row := by
    have hrow : (R_rat.submatrix e id).row = (R_rat.row ∘ a) ∘ e₀ := by
      ext idx j; rfl
    rw [hrow]
    exact hli.comp e₀ e₀.injective
  have hunit_rat : IsUnit (R_rat.submatrix e id) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hli_sub
  have hdet_rat_ne : (R_rat.submatrix e id).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit_rat |>.ne_zero
  have hsub_map : R_rat.submatrix e id =
      (algebraMap ℝ[X] K).mapMatrix (sys.rosenbrockPoly.submatrix e id) := by
    ext idx j; rfl
  let P : ℝ[X] := (sys.rosenbrockPoly.submatrix e id).det
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hdet_rat_ne
    rw [hsub_map, ← RingHom.map_det]
    change algebraMap ℝ[X] K P = 0
    rw [h0, map_zero]
  obtain ⟨r, hr⟩ := exists_real_eval_ne_zero hP_ne
  let φ : ℝ[X] →+* ℂ :=
    (Polynomial.evalRingHom (Complex.ofReal r)).comp (Polynomial.mapRingHom Complex.ofRealHom)
  have hφ_eval : ∀ q : ℝ[X], φ q = Complex.ofReal (q.eval r) := by
    intro q
    change Polynomial.eval (Complex.ofRealHom r) (q.map Complex.ofRealHom) =
      Complex.ofRealHom (q.eval r)
    rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]
    simp
  have hφ_mat : sys.rosenbrockPoly.map φ = sys.rosenbrockMatrix (Complex.ofReal r) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;>
        simp [rosenbrockPoly, statePencil, mapPolyC, φ, hij]
    · simp [rosenbrockPoly, mapPolyC, φ]
    · simp [rosenbrockPoly, mapPolyC, φ]
    · simp [rosenbrockPoly, mapPolyC, φ]
  have hsub_ℂ : (sys.rosenbrockMatrix (Complex.ofReal r)).submatrix e id =
      φ.mapMatrix (sys.rosenbrockPoly.submatrix e id) := by
    rw [← hφ_mat]; ext idx j; rfl
  have hdet_ℂ_ne : ((sys.rosenbrockMatrix (Complex.ofReal r)).submatrix e id).det ≠ 0 := by
    rw [hsub_ℂ, ← RingHom.map_det, hφ_eval P]
    exact Complex.ofReal_ne_zero.mpr hr
  have hunit_ℂ : IsUnit ((sys.rosenbrockMatrix (Complex.ofReal r)).submatrix e id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ℂ_ne.isUnit
  have hrank_sub :
      ((sys.rosenbrockMatrix (Complex.ofReal r)).submatrix e id).rank = n + m := by
    rw [Matrix.rank_of_isUnit _ hunit_ℂ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hge : n + m ≤ (sys.rosenbrockMatrix (Complex.ofReal r)).rank := by
    rw [← hrank_sub]
    exact Matrix.rank_submatrix_le _ e id
  exact Nat.not_lt.mpr hge (h_lt (Complex.ofReal r))

private theorem exists_rosenbrock_rank_of_isLeftInvertible (sys : LinearSystem n m p)
    (hinv : sys.IsLeftInvertible) :
    ∃ z : ℂ, (sys.rosenbrockMatrix z).rank = n + m := by
  classical
  by_contra hno
  push Not at hno
  have h_lt : ∀ z : ℂ, (sys.rosenbrockMatrix z).rank < n + m := fun z ↦
    lt_of_le_of_ne (sys.rank_rosenbrockMatrix_le_add_input z) (hno z)
  let K := FractionRing ℝ[X]
  let R_rat : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin m) K :=
    sys.rosenbrockPoly.map (algebraMap ℝ[X] K)
  obtain ⟨v, hv_ker, hv_ne⟩ := exists_mem_ne_zero_of_ne_bot (sys.ker_rosenbrockRat_ne_bot h_lt)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℝ[X]) v
  choose vP hvP using hb
  have hb_ne : (b : ℝ[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hbK_ne : algebraMap ℝ[X] K (b : ℝ[X]) ≠ 0 := fun h0 ↦
    hb_ne (IsFractionRing.injective ℝ[X] K (h0.trans (map_zero _).symm))
  have hvP_ne : vP ≠ 0 := by
    obtain ⟨idx, hidx⟩ : ∃ idx, v idx ≠ 0 := Function.ne_iff.mp hv_ne
    intro hvP0
    have hmul : algebraMap ℝ[X] K (b : ℝ[X]) * v idx = 0 := by
      rw [← Algebra.smul_def, ← hvP idx, hvP0]
      simp
    exact mul_ne_zero hbK_ne hidx hmul
  have hR_vP : sys.rosenbrockPoly *ᵥ vP = 0 := by
    funext row
    apply IsFractionRing.injective ℝ[X] K
    rw [Pi.zero_apply, map_zero]
    have hrow : algebraMap ℝ[X] K ((sys.rosenbrockPoly *ᵥ vP) row) =
        (R_rat *ᵥ fun idx ↦ algebraMap ℝ[X] K (vP idx)) row := by
      simp [R_rat, Matrix.mulVec, dotProduct]
    have hsmul : (fun idx ↦ algebraMap ℝ[X] K (vP idx)) =
        algebraMap ℝ[X] K (b : ℝ[X]) • v := by
      funext idx
      rw [hvP idx, Pi.smul_apply, Algebra.smul_def]
      rfl
    rw [hrow, hsmul, Matrix.mulVec_smul]
    have hv0 : R_rat *ᵥ v = 0 := hv_ker
    simp [hv0]
  let xP : Fin n → ℝ[X] := vP ∘ Sum.inl
  let uP : Fin m → ℝ[X] := vP ∘ Sum.inr
  have hvP_split : vP = Sum.elim xP uP := by
    funext idx; rcases idx with _ | _ <;> rfl
  rw [hvP_split] at hR_vP hvP_ne
  simp only [rosenbrockPoly, Matrix.fromBlocks_mulVec] at hR_vP
  have hxP_eq : sys.statePencil *ᵥ xP + mapPolyC sys.B *ᵥ uP = 0 :=
    funext fun i ↦ congrFun hR_vP (Sum.inl i)
  have hyP_eq : mapPolyC sys.C *ᵥ xP + mapPolyC sys.D *ᵥ uP = 0 :=
    funext fun j ↦ congrFun hR_vP (Sum.inr j)
  have huP_ne : uP ≠ 0 := by
    intro huP0
    have hxP_ne : xP ≠ 0 := fun hxP0 ↦ hvP_ne (by simp [hxP0, huP0])
    let Sx := Finset.univ.filter (fun i : Fin n ↦ xP i ≠ 0)
    have hSx_ne : Sx.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxP_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image Sx (fun i ↦ (xP i).natDegree) hSx_ne
    have hi₀_ne : xP i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    let d₀ := (xP i₀).natDegree
    have hcoeff_above : ∀ j : Fin n, (xP j).coeff (d₀ + 1) = 0 := by
      intro j
      by_cases h0 : xP j = 0
      · simp [h0]
      · have hj_le : (xP j).natDegree ≤ d₀ :=
          hi₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hj_le)
    have hrow_i₀ := congrFun hxP_eq i₀
    simp only [statePencil, huP0, Matrix.mulVec_zero, add_zero, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      sub_eq_zero] at hrow_i₀
    have hcoeff_eq := congrArg (fun q : ℝ[X] ↦ q.coeff (d₀ + 1)) hrow_i₀
    have hrhs : ((Polynomial.X : ℝ[X]) • xP i₀).coeff (d₀ + 1) = (xP i₀).coeff d₀ := by
      rw [smul_eq_mul, Polynomial.coeff_X_mul]
    have hlhs : ((mapPolyC sys.A *ᵥ xP) i₀).coeff (d₀ + 1) = 0 := by
      simp [mapPolyC, Matrix.mulVec, dotProduct, Polynomial.coeff_C_mul, hcoeff_above]
    rw [hlhs, hrhs] at hcoeff_eq
    exact Polynomial.leadingCoeff_ne_zero.mpr hi₀_ne hcoeff_eq.symm
  let d : ℕ :=
    (Finset.univ.sup fun i : Fin n ↦ (xP i).natDegree) ⊔
      (Finset.univ.sup fun l : Fin m ↦ (uP l).natDegree) + 1
  have hxP_gt : ∀ (i : Fin n) (r : ℕ), d ≤ r → (xP i).coeff r = 0 := by
    intro i r hr
    by_cases h0 : xP i = 0
    · simp [h0]
    · have hle : (xP i).natDegree ≤ Finset.univ.sup fun j : Fin n ↦ (xP j).natDegree :=
        Finset.le_sup (f := fun j : Fin n ↦ (xP j).natDegree) (Finset.mem_univ i)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [d] at hr; omega)
  let u : ℕ → Fin m → ℝ := fun k l ↦ if k ≤ d then (uP l).coeff (d - k) else 0
  have hu_ne : u ≠ 0 := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp huP_ne
    have hlead : (uP l).coeff (uP l).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hl
    have hdeg_le : (uP l).natDegree ≤ d := by
      have hle : (uP l).natDegree ≤ Finset.univ.sup fun j : Fin m ↦ (uP j).natDegree :=
        Finset.le_sup (f := fun j : Fin m ↦ (uP j).natDegree) (Finset.mem_univ l)
      dsimp [d]; omega
    intro hu0
    have hval := congrFun (congrFun hu0 (d - (uP l).natDegree)) l
    have hk_le : d - (uP l).natDegree ≤ d := Nat.sub_le d _
    have hsub : d - (d - (uP l).natDegree) = (uP l).natDegree := Nat.sub_sub_self hdeg_le
    simp only [u, hk_le, ↓reduceIte, hsub, Pi.zero_apply] at hval
    exact hlead hval
  have hcoeff_rel : ∀ r : ℕ,
      sys.A *ᵥ (fun j ↦ (xP j).coeff r) + sys.B *ᵥ (fun l ↦ (uP l).coeff r) =
        fun i ↦ (Polynomial.X * xP i).coeff r := by
    intro r
    ext i
    have hi := congrArg (fun q : ℝ[X] ↦ q.coeff r) (congrFun hxP_eq i)
    simp only [statePencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_zero] at hi
    have hA_c : ((mapPolyC sys.A *ᵥ xP) i).coeff r =
        (sys.A *ᵥ fun j ↦ (xP j).coeff r) i := by
      simp [mapPolyC, Matrix.mulVec, dotProduct, Polynomial.coeff_C_mul]
    have hB_c : ((mapPolyC sys.B *ᵥ uP) i).coeff r =
        (sys.B *ᵥ fun l ↦ (uP l).coeff r) i := by
      simp [mapPolyC, Matrix.mulVec, dotProduct, Polynomial.coeff_C_mul]
    rw [hA_c, hB_c] at hi
    simp only [Pi.add_apply]
    linarith
  have htraj : ∀ k : ℕ,
      sys.stateTraj 0 u k = fun i ↦ if k ≤ d then (xP i).coeff (d - k) else 0 := by
    intro k
    induction k with
    | zero =>
      ext i
      simp [hxP_gt i d le_rfl]
    | succ k ih =>
      rw [stateTraj_succ, ih]
      by_cases hk_lt : k < d
      · have hk_le : k ≤ d := Nat.le_of_lt hk_lt
        have hk1_le : k + 1 ≤ d := hk_lt
        have hsub : d - k = (d - (k + 1)) + 1 := by omega
        have hu_k : u k = fun l ↦ (uP l).coeff ((d - (k + 1)) + 1) := by
          ext l; simp [u, hk_le, hsub]
        have hx_k : (fun i ↦ if k ≤ d then (xP i).coeff (d - k) else 0) =
            fun i ↦ (xP i).coeff ((d - (k + 1)) + 1) := by
          ext i; simp [hk_le, hsub]
        rw [hx_k, hu_k, hcoeff_rel ((d - (k + 1)) + 1)]
        ext i
        simp [hk1_le, Polynomial.coeff_X_mul]
      · by_cases hk_eq : k = d
        · rw [hk_eq]
          have hk1_nle : ¬ d + 1 ≤ d := by omega
          have hu_k : u d = fun l ↦ (uP l).coeff 0 := by ext l; simp [u]
          have hx_k : (fun i ↦ if d ≤ d then (xP i).coeff (d - d) else 0) =
              fun i ↦ (xP i).coeff 0 := by ext i; simp
          rw [hx_k, hu_k, hcoeff_rel 0]
          ext i
          simp [hk1_nle]
        · have hk_nle : ¬ k ≤ d := by omega
          have hk1_nle : ¬ k + 1 ≤ d := by omega
          have hu_k : u k = 0 := by ext l; simp [u, hk_nle]
          have hx_k : (fun i ↦ if k ≤ d then (xP i).coeff (d - k) else 0) = 0 := by
            ext i; simp [hk_nle]
          rw [hx_k, hu_k, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
          ext i; simp [hk1_nle]
  have hy_zero : sys.zeroResponse u = 0 := by
    ext k j
    rw [zeroResponse_apply, htraj k]
    by_cases hk : k ≤ d
    · have hu_k : u k = fun l ↦ (uP l).coeff (d - k) := by ext l; simp [u, hk]
      have hx_k : (fun i ↦ if k ≤ d then (xP i).coeff (d - k) else 0) =
          fun i ↦ (xP i).coeff (d - k) := by ext i; simp [hk]
      rw [hx_k, hu_k]
      have hj := congrArg (fun q : ℝ[X] ↦ q.coeff (d - k)) (congrFun hyP_eq j)
      simpa [mapPolyC, Matrix.mulVec, dotProduct, Polynomial.coeff_add,
        Polynomial.coeff_C_mul] using hj
    · have hu_k : u k = 0 := by ext l; simp [u, hk]
      have hx_k : (fun i ↦ if k ≤ d then (xP i).coeff (d - k) else 0) = 0 := by
        ext i; simp [hk]
      simp [hx_k, hu_k]
  exact hu_ne ((sys.isLeftInvertible_iff_eq_zero).mp hinv u hy_zero)

private theorem rank_rosenbrockMatrix_lt_of_poly_ker (sys : LinearSystem n m p)
    {xP : Fin n → ℝ[X]} {uP : Fin m → ℝ[X]} (huP : uP ≠ 0)
    (hxP : sys.statePencil *ᵥ xP + mapPolyC sys.B *ᵥ uP = 0)
    (hyP : mapPolyC sys.C *ᵥ xP + mapPolyC sys.D *ᵥ uP = 0) (z₀ : ℂ) :
    (sys.rosenbrockMatrix z₀).rank < n + m := by
  let R_ℂ : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin m) ℂ[X] :=
    sys.rosenbrockPoly.map (Polynomial.map Complex.ofRealHom)
  have heval_mat : R_ℂ.map (Polynomial.eval z₀) = sys.rosenbrockMatrix z₀ := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;>
        simp [R_ℂ, rosenbrockPoly, statePencil, mapPolyC, hij]
    · simp [R_ℂ, rosenbrockPoly, mapPolyC]
    · simp [R_ℂ, rosenbrockPoly, mapPolyC]
    · simp [R_ℂ, rosenbrockPoly, mapPolyC]
  let P_init : (Fin n ⊕ Fin m) → ℂ[X] :=
    fun idx ↦ (Sum.elim xP uP idx).map Complex.ofRealHom
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp huP
  have hP_l₀ : P_init (Sum.inr l₀) ≠ 0 := by
    intro h0
    apply hl₀
    exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      (h0.trans (Polynomial.map_zero Complex.ofRealHom).symm)
  have hR_init : R_ℂ *ᵥ P_init = 0 := by
    have hreal : sys.rosenbrockPoly *ᵥ Sum.elim xP uP = 0 := by
      simp only [rosenbrockPoly, Matrix.fromBlocks_mulVec]
      funext idx
      rcases idx with i | j
      · exact congrFun hxP i
      · exact congrFun hyP j
    funext row
    have hrow := congrArg (Polynomial.mapRingHom Complex.ofRealHom) (congrFun hreal row)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero,
      Polynomial.coe_mapRingHom] at hrow
    simpa only [R_ℂ, P_init, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] using hrow
  have hexists_ker : ∃ v : (Fin n ⊕ Fin m) → ℂ, v ≠ 0 ∧ sys.rosenbrockMatrix z₀ *ᵥ v = 0 := by
    suffices ∀ (k : ℕ) (P_vec : (Fin n ⊕ Fin m) → ℂ[X]),
        P_vec (Sum.inr l₀) ≠ 0 → (P_vec (Sum.inr l₀)).natDegree = k → R_ℂ *ᵥ P_vec = 0 →
          ∃ v : (Fin n ⊕ Fin m) → ℂ, v ≠ 0 ∧ sys.rosenbrockMatrix z₀ *ᵥ v = 0 from
      this (P_init (Sum.inr l₀)).natDegree P_init hP_l₀ rfl hR_init
    intro k
    induction k with
    | zero =>
      intro P_vec hnz hdeg hR_P
      let v : (Fin n ⊕ Fin m) → ℂ := fun idx ↦ (P_vec idx).eval z₀
      have hv_ne : v ≠ 0 := by
        intro hv0
        have heval0 : (P_vec (Sum.inr l₀)).eval z₀ = 0 := congrFun hv0 (Sum.inr l₀)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C] at heval0
        exact hnz (Polynomial.eq_C_of_natDegree_eq_zero hdeg ▸ by simp [heval0])
      refine ⟨v, hv_ne, ?_⟩
      rw [← heval_mat]
      funext row
      have hrow := congrArg (Polynomial.evalRingHom z₀) (congrFun hR_P row)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero,
        Polynomial.coe_evalRingHom] at hrow
      simpa only [v, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] using hrow
    | succ k ih =>
      intro P_vec hnz hdeg hR_P
      let v : (Fin n ⊕ Fin m) → ℂ := fun idx ↦ (P_vec idx).eval z₀
      by_cases hv_ne : v ≠ 0
      · refine ⟨v, hv_ne, ?_⟩
        rw [← heval_mat]
        funext row
        have hrow := congrArg (Polynomial.evalRingHom z₀) (congrFun hR_P row)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero,
          Polynomial.coe_evalRingHom] at hrow
        simpa only [v, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] using hrow
      · push Not at hv_ne
        have hdvd : ∀ idx, (Polynomial.X - Polynomial.C z₀) ∣ P_vec idx := fun idx ↦
          Polynomial.dvd_iff_isRoot.mpr (congrFun hv_ne idx)
        choose Q_vec hQ_vec using hdvd
        have hlin_ne : (Polynomial.X - Polynomial.C z₀ : ℂ[X]) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero z₀
        have hQ_nz : Q_vec (Sum.inr l₀) ≠ 0 := fun h0 ↦
          hnz (by simp [hQ_vec (Sum.inr l₀), h0])
        have hQ_deg : (Q_vec (Sum.inr l₀)).natDegree = k := by
          have hmul := Polynomial.natDegree_mul hlin_ne hQ_nz
          rw [← hQ_vec (Sum.inr l₀), hdeg, Polynomial.natDegree_X_sub_C] at hmul
          omega
        have hR_Q : R_ℂ *ᵥ Q_vec = 0 := by
          have hsmul : P_vec = (Polynomial.X - Polynomial.C z₀) • Q_vec :=
            funext hQ_vec
          rw [hsmul, Matrix.mulVec_smul] at hR_P
          funext row
          exact (mul_eq_zero.mp (congrFun hR_P row)).resolve_left hlin_ne
        exact ih Q_vec hQ_nz hQ_deg hR_Q
  obtain ⟨v, hv_ne, hv_ker⟩ := hexists_ker
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (sys.rosenbrockMatrix z₀).mulVecLin) := by
    have _ : Nontrivial (LinearMap.ker (sys.rosenbrockMatrix z₀).mulVecLin) :=
      ⟨⟨⟨v, hv_ker⟩, 0, Subtype.coe_ne_coe.mp hv_ne⟩⟩
    exact Module.finrank_pos
  have hrn := (sys.rosenbrockMatrix z₀).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hrn
  change (sys.rosenbrockMatrix z₀).rank +
    Module.finrank ℂ (LinearMap.ker (sys.rosenbrockMatrix z₀).mulVecLin) = n + m at hrn
  omega

private theorem exists_poly_ker_of_mem_inf_ne_zero (sys : LinearSystem n m p) {xstar : Fin n → ℝ}
    (hx_ne : xstar ≠ 0) (hxV : xstar ∈ sys.weaklyUnobsSubspace)
    (hxT : xstar ∈ sys.stronglyReachSubspace) :
    ∃ (xP : Fin n → ℝ[X]) (uP : Fin m → ℝ[X]),
      uP ≠ 0 ∧
        sys.statePencil *ᵥ xP + mapPolyC sys.B *ᵥ uP = 0 ∧
        mapPolyC sys.C *ᵥ xP + mapPolyC sys.D *ᵥ uP = 0 := by
  classical
  obtain ⟨u₁, N, hresp₁, hctrb₁⟩ := (sys.mem_stronglyReachSubspace_iff).mp hxT
  have hy₁_zero : ∀ k < N, sys.C *ᵥ sys.stateTraj 0 u₁ k + sys.D *ᵥ u₁ k = 0 := by
    intro k hk
    have hwin := sys.flattenTuple_seqSlice_infResponse 0 u₁ 0 N
    rw [stateTraj_zero, Matrix.mulVec_zero, zero_add, hresp₁] at hwin
    ext j
    simpa using congrFun hwin (⟨k, hk⟩, j)
  have hxN : sys.stateTraj 0 u₁ N = xstar := by
    rw [sys.stateTraj_eq_pow_add_ctrbMatrix 0 u₁ N, Matrix.mulVec_zero, zero_add, hctrb₁]
  let X_reach : ℕ → Fin n → ℝ[X] := fun k ↦
    Nat.rec 0 (fun t acc ↦ (Polynomial.X : ℝ[X]) • acc + constPolyVec (sys.stateTraj 0 u₁ t)) k
  let W_reach : ℕ → Fin m → ℝ[X] := fun k ↦
    Nat.rec 0 (fun t acc ↦ (Polynomial.X : ℝ[X]) • acc + constPolyVec (u₁ t)) k
  have hreach_dyn : ∀ k : ℕ,
      sys.statePencil *ᵥ X_reach k + mapPolyC sys.B *ᵥ W_reach k =
        constPolyVec (sys.stateTraj 0 u₁ k) := by
    intro k
    induction k with
    | zero =>
      simp [X_reach, W_reach, constPolyVec_zero]
    | succ k ih =>
      change sys.statePencil *ᵥ
          ((Polynomial.X : ℝ[X]) • X_reach k + constPolyVec (sys.stateTraj 0 u₁ k)) +
        mapPolyC sys.B *ᵥ ((Polynomial.X : ℝ[X]) • W_reach k + constPolyVec (u₁ k)) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hmid : sys.statePencil *ᵥ constPolyVec (sys.stateTraj 0 u₁ k) +
          mapPolyC sys.B *ᵥ constPolyVec (u₁ k) =
            constPolyVec (sys.stateTraj 0 u₁ (k + 1)) -
              (Polynomial.X : ℝ[X]) • constPolyVec (sys.stateTraj 0 u₁ k) := by
        rw [statePencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          mapPolyC_mulVec_constPolyVec, mapPolyC_mulVec_constPolyVec, stateTraj_succ,
          constPolyVec_add]
        abel
      have Rearr :
          (Polynomial.X : ℝ[X]) • sys.statePencil *ᵥ X_reach k +
              sys.statePencil *ᵥ constPolyVec (sys.stateTraj 0 u₁ k) +
            ((Polynomial.X : ℝ[X]) • mapPolyC sys.B *ᵥ W_reach k +
              mapPolyC sys.B *ᵥ constPolyVec (u₁ k)) =
            (Polynomial.X : ℝ[X]) • (sys.statePencil *ᵥ X_reach k + mapPolyC sys.B *ᵥ W_reach k) +
            (sys.statePencil *ᵥ constPolyVec (sys.stateTraj 0 u₁ k) +
              mapPolyC sys.B *ᵥ constPolyVec (u₁ k)) := by
        rw [smul_add]; abel
      rw [Rearr, ih, hmid]
      abel
  have hreach_out : ∀ k ≤ N,
      mapPolyC sys.C *ᵥ X_reach k + mapPolyC sys.D *ᵥ W_reach k = 0 := by
    intro k hk
    induction k with
    | zero => simp [X_reach, W_reach]
    | succ k ih =>
      change mapPolyC sys.C *ᵥ
          ((Polynomial.X : ℝ[X]) • X_reach k + constPolyVec (sys.stateTraj 0 u₁ k)) +
        mapPolyC sys.D *ᵥ ((Polynomial.X : ℝ[X]) • W_reach k + constPolyVec (u₁ k)) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        mapPolyC_mulVec_constPolyVec, mapPolyC_mulVec_constPolyVec]
      have Rearr :
          (Polynomial.X : ℝ[X]) • mapPolyC sys.C *ᵥ X_reach k +
              constPolyVec (sys.C *ᵥ sys.stateTraj 0 u₁ k) +
            ((Polynomial.X : ℝ[X]) • mapPolyC sys.D *ᵥ W_reach k + constPolyVec (sys.D *ᵥ u₁ k)) =
            (Polynomial.X : ℝ[X]) • (mapPolyC sys.C *ᵥ X_reach k + mapPolyC sys.D *ᵥ W_reach k) +
            constPolyVec (sys.C *ᵥ sys.stateTraj 0 u₁ k + sys.D *ᵥ u₁ k) := by
        rw [smul_add, constPolyVec_add]; abel
      rw [Rearr, ih (Nat.le_of_succ_le hk), hy₁_zero k (Nat.lt_of_succ_le hk), constPolyVec_zero,
        smul_zero, add_zero]
  have hW_reach_ne : W_reach N ≠ 0 := by
    intro hW0
    have hall0 : ∀ k : ℕ, W_reach k = 0 → ∀ t < k, u₁ t = 0 := by
      intro k
      induction k with
      | zero => intro _ t ht; exact absurd ht (Nat.not_lt_zero t)
      | succ k ih =>
        intro hk0
        change (Polynomial.X : ℝ[X]) • W_reach k + constPolyVec (u₁ k) = 0 at hk0
        have hu_k : u₁ k = 0 := by
          ext l
          simpa [constPolyVec] using congrArg (fun q : ℝ[X] ↦ q.coeff 0) (congrFun hk0 l)
        have hWk : W_reach k = 0 := by
          rw [hu_k, constPolyVec_zero, add_zero] at hk0
          funext l
          exact (mul_eq_zero.mp (congrFun hk0 l)).resolve_left Polynomial.X_ne_zero
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · exact ih hWk t hlt
        · exact hu_k
    have htraj0 : sys.stateTraj 0 u₁ N = sys.stateTraj 0 0 N :=
      sys.stateTraj_congr 0 (fun t ht ↦ hall0 N hW0 t ht)
    rw [stateTraj_zero_zero, Pi.zero_apply] at htraj0
    exact hx_ne (hxN.symm.trans htraj0)
  let V := sys.weaklyUnobsSubspace
  let b := Module.finBasis ℝ V
  choose u_b hu_b using fun i : Fin (Module.finrank ℝ V) ↦
    sys.exists_step_of_mem_weaklyUnobsSubspace (b i).2
  let F : V →ₗ[ℝ] (Fin m → ℝ) := b.constr ℝ u_b
  have hF_CD : ∀ v : V, sys.C *ᵥ v.1 + sys.D *ᵥ F v = 0 := by
    let g₁ : V →ₗ[ℝ] (Fin p → ℝ) :=
      sys.C.mulVecLin.comp V.subtype + sys.D.mulVecLin.comp F
    have hg₁ : g₁ = 0 := b.ext fun i ↦ by
      simpa [g₁, F] using (hu_b i).1
    intro v
    exact LinearMap.congr_fun hg₁ v
  let g₂ : V →ₗ[ℝ] (Fin n → ℝ) :=
    sys.A.mulVecLin.comp V.subtype + sys.B.mulVecLin.comp F
  have hg₂_mem : ∀ v : V, g₂ v ∈ V := by
    intro v
    rw [← b.sum_repr v, map_sum]
    refine Submodule.sum_mem V fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem V (b.repr v i) ?_
    change sys.A *ᵥ (b i).1 + sys.B *ᵥ F (b i) ∈ V
    rw [Module.Basis.constr_basis]
    exact (hu_b i).2
  let L : V →ₗ[ℝ] V := g₂.codRestrict V hg₂_mem
  let ch : ℝ[X] := L.charpoly
  let r := Module.finrank ℝ V
  let v₀ : V := ⟨xstar, hxV⟩
  have hr_pos : 0 < r := by
    have _ : Nontrivial V := ⟨⟨v₀, 0, Subtype.coe_ne_coe.mp hx_ne⟩⟩
    exact Module.finrank_pos
  have hch_deg : ch.natDegree = r := L.charpoly_natDegree
  have hch_monic : ch.Monic := L.charpoly_monic
  let G : ℕ → Fin n → ℝ[X] := fun j ↦
    Nat.rec 0 (fun t acc ↦ (Polynomial.X : ℝ[X]) • acc + constPolyVec (((L ^ t) v₀).1)) j
  let FG : ℕ → Fin m → ℝ[X] := fun j ↦
    Nat.rec 0 (fun t acc ↦ (Polynomial.X : ℝ[X]) • acc + constPolyVec (F ((L ^ t) v₀))) j
  have hG_dyn : ∀ j : ℕ,
      sys.statePencil *ᵥ G j + mapPolyC sys.B *ᵥ FG j =
        constPolyVec (((L ^ j) v₀).1) - (Polynomial.X : ℝ[X]) ^ j • constPolyVec xstar := by
    intro j
    induction j with
    | zero =>
      simp [G, FG, v₀]
    | succ j ih =>
      change sys.statePencil *ᵥ ((Polynomial.X : ℝ[X]) • G j + constPolyVec (((L ^ j) v₀).1)) +
        mapPolyC sys.B *ᵥ ((Polynomial.X : ℝ[X]) • FG j + constPolyVec (F ((L ^ j) v₀))) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hL_pow : ((L ^ (j + 1)) v₀).1 = sys.A *ᵥ ((L ^ j) v₀).1 + sys.B *ᵥ F ((L ^ j) v₀) := by
        rw [pow_succ' L j]
        rfl
      have hmid : sys.statePencil *ᵥ constPolyVec (((L ^ j) v₀).1) +
          mapPolyC sys.B *ᵥ constPolyVec (F ((L ^ j) v₀)) =
            constPolyVec (((L ^ (j + 1)) v₀).1) -
              (Polynomial.X : ℝ[X]) • constPolyVec (((L ^ j) v₀).1) := by
        rw [statePencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          mapPolyC_mulVec_constPolyVec, mapPolyC_mulVec_constPolyVec, hL_pow, constPolyVec_add]
        abel
      have Rearr :
          (Polynomial.X : ℝ[X]) • sys.statePencil *ᵥ G j +
              sys.statePencil *ᵥ constPolyVec (((L ^ j) v₀).1) +
            ((Polynomial.X : ℝ[X]) • mapPolyC sys.B *ᵥ FG j +
              mapPolyC sys.B *ᵥ constPolyVec (F ((L ^ j) v₀))) =
            (Polynomial.X : ℝ[X]) • (sys.statePencil *ᵥ G j + mapPolyC sys.B *ᵥ FG j) +
            (sys.statePencil *ᵥ constPolyVec (((L ^ j) v₀).1) +
              mapPolyC sys.B *ᵥ constPolyVec (F ((L ^ j) v₀))) := by
        rw [smul_add]; abel
      rw [Rearr, ih, hmid, smul_sub, ← mul_smul, ← pow_succ']
      abel
  have hG_out : ∀ j : ℕ,
      mapPolyC sys.C *ᵥ G j + mapPolyC sys.D *ᵥ FG j = 0 := by
    intro j
    induction j with
    | zero => simp [G, FG]
    | succ j ih =>
      change mapPolyC sys.C *ᵥ
          ((Polynomial.X : ℝ[X]) • G j + constPolyVec (((L ^ j) v₀).1)) +
        mapPolyC sys.D *ᵥ ((Polynomial.X : ℝ[X]) • FG j + constPolyVec (F ((L ^ j) v₀))) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        mapPolyC_mulVec_constPolyVec, mapPolyC_mulVec_constPolyVec]
      have Rearr :
          (Polynomial.X : ℝ[X]) • mapPolyC sys.C *ᵥ G j +
              constPolyVec (sys.C *ᵥ ((L ^ j) v₀).1) +
            ((Polynomial.X : ℝ[X]) • mapPolyC sys.D *ᵥ FG j +
              constPolyVec (sys.D *ᵥ F ((L ^ j) v₀))) =
            (Polynomial.X : ℝ[X]) • (mapPolyC sys.C *ᵥ G j + mapPolyC sys.D *ᵥ FG j) +
            constPolyVec (sys.C *ᵥ ((L ^ j) v₀).1 + sys.D *ᵥ F ((L ^ j) v₀)) := by
        rw [smul_add, constPolyVec_add]; abel
      rw [Rearr, ih, hF_CD ((L ^ j) v₀), constPolyVec_zero, smul_zero, add_zero]
  have hFG_deg : ∀ (j : ℕ) (l : Fin m), j ≤ r → (FG j l).natDegree < r := by
    intro j l hj
    have haux : ∀ t : ℕ, (FG t l).natDegree < max 1 t := by
      intro t
      induction t with
      | zero => simp [FG]
      | succ t iht =>
        change ((Polynomial.X : ℝ[X]) * FG t l + Polynomial.C (F ((L ^ t) v₀) l)).natDegree <
          max 1 (t + 1)
        have hmax : max 1 (t + 1) = t + 1 := by omega
        rw [hmax]
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
        · rcases eq_or_ne (FG t l) 0 with h0 | h0
          · rw [h0, mul_zero, Polynomial.natDegree_zero]
            exact Nat.succ_pos t
          · have ht0 : t ≠ 0 := by rintro rfl; exact h0 (by simp [FG])
            rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
            have := iht; omega
        · rw [Polynomial.natDegree_C]; exact Nat.succ_pos t
    exact lt_of_lt_of_le (haux j) (max_le hr_pos hj)
  let Q : Fin n → ℝ[X] := ∑ j ∈ Finset.range (r + 1), Polynomial.C (ch.coeff j) • G j
  let FQ : Fin m → ℝ[X] := ∑ j ∈ Finset.range (r + 1), Polynomial.C (ch.coeff j) • FG j
  have hFQ_deg : ∀ l : Fin m, (FQ l).natDegree < r := by
    intro l
    have hval : FQ l = ∑ j ∈ Finset.range (r + 1), Polynomial.C (ch.coeff j) * FG j l := by
      simp [FQ, Finset.sum_apply]
    rw [hval]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hr_pos, fun j hj ↦ ?_⟩
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    exact hFG_deg j l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hch_sum : ch = ∑ j ∈ Finset.range (r + 1), Polynomial.C (ch.coeff j) * Polynomial.X ^ j := by
    have hp := Polynomial.as_sum_range' ch (r + 1) (by rw [hch_deg]; omega)
    conv_lhs => rw [hp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have haeval0 : (∑ j ∈ Finset.range (r + 1), ch.coeff j • ((L ^ j) v₀)).1 = 0 := by
    have hch0 := LinearMap.congr_fun L.aeval_self_charpoly v₀
    conv_lhs at hch0 => rw [show L.charpoly = ch from rfl, hch_sum]
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.zero_apply] at hch0
    exact congrArg Subtype.val hch0
  have hQ_dyn : sys.statePencil *ᵥ Q + mapPolyC sys.B *ᵥ FQ = -(ch • constPolyVec xstar) := by
    simp only [Q, FQ, Matrix.mulVec_sum, Matrix.mulVec_smul, ← Finset.sum_add_distrib,
      ← smul_add, hG_dyn, smul_sub, Finset.sum_sub_distrib]
    have hterm1 : (∑ j ∈ Finset.range (r + 1),
        Polynomial.C (ch.coeff j) • constPolyVec (((L ^ j) v₀).1)) = 0 := by
      have heq : (∑ j ∈ Finset.range (r + 1),
          Polynomial.C (ch.coeff j) • constPolyVec (((L ^ j) v₀).1)) =
          constPolyVec (∑ j ∈ Finset.range (r + 1), ch.coeff j • ((L ^ j) v₀).1) := by
        ext i
        simp [constPolyVec, Finset.sum_apply, ← map_mul, ← map_sum]
      have hsub_sum : (∑ j ∈ Finset.range (r + 1), ch.coeff j • ((L ^ j) v₀).1) =
          (∑ j ∈ Finset.range (r + 1), ch.coeff j • ((L ^ j) v₀)).1 := by
        simp
      rw [heq, hsub_sum, haeval0, constPolyVec_zero]
    have hterm2 : (∑ j ∈ Finset.range (r + 1),
        Polynomial.C (ch.coeff j) • ((Polynomial.X : ℝ[X]) ^ j • constPolyVec xstar)) =
        ch • constPolyVec xstar := by
      conv_rhs => rw [hch_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul]
    rw [hterm1, hterm2, zero_sub]
  have hQ_out : mapPolyC sys.C *ᵥ Q + mapPolyC sys.D *ᵥ FQ = 0 := by
    simp [Q, FQ, Matrix.mulVec_sum, Matrix.mulVec_smul, ← Finset.sum_add_distrib,
      ← smul_add, hG_out]
  refine ⟨ch • X_reach N + Q, ch • W_reach N + FQ, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.mp hW_reach_ne
    intro h0
    have hl_eq := congrFun h0 l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl_eq
    have hdeg1 : (ch * W_reach N l).natDegree = r + (W_reach N l).natDegree := by
      rw [Polynomial.natDegree_mul hch_monic.ne_zero hl, hch_deg]
    have hdeg_lt : (FQ l).natDegree < (ch * W_reach N l).natDegree := by
      have := hFQ_deg l; omega
    have hdeg_sum : (ch * W_reach N l + FQ l).natDegree = (ch * W_reach N l).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt
    rw [hl_eq, Polynomial.natDegree_zero] at hdeg_sum
    omega
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have Rearr :
        ch • sys.statePencil *ᵥ X_reach N + sys.statePencil *ᵥ Q +
          (ch • mapPolyC sys.B *ᵥ W_reach N + mapPolyC sys.B *ᵥ FQ) =
          ch • (sys.statePencil *ᵥ X_reach N + mapPolyC sys.B *ᵥ W_reach N) +
          (sys.statePencil *ᵥ Q + mapPolyC sys.B *ᵥ FQ) := by
      rw [smul_add]; abel
    rw [Rearr, hreach_dyn N, hxN, hQ_dyn, add_neg_cancel]
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have Rearr :
        ch • mapPolyC sys.C *ᵥ X_reach N + mapPolyC sys.C *ᵥ Q +
          (ch • mapPolyC sys.D *ᵥ W_reach N + mapPolyC sys.D *ᵥ FQ) =
          ch • (mapPolyC sys.C *ᵥ X_reach N + mapPolyC sys.D *ᵥ W_reach N) +
          (mapPolyC sys.C *ᵥ Q + mapPolyC sys.D *ᵥ FQ) := by
      rw [smul_add]; abel
    rw [Rearr, hreach_out N le_rfl, hQ_out, smul_zero, add_zero]

private theorem isLeftInvertible_of_exists_rosenbrock_rank (sys : LinearSystem n m p)
    (h : ∃ z : ℂ, (sys.rosenbrockMatrix z).rank = n + m) :
    sys.IsLeftInvertible := by
  obtain ⟨z₀, hz₀⟩ := h
  rw [sys.isLeftInvertible_iff_geom]
  by_contra hnot
  rcases not_and_or.mp hnot with hVT_ne | hBD_ne
  · obtain ⟨xstar, ⟨hxV, hxT⟩, hx_ne⟩ := exists_mem_ne_zero_of_ne_bot hVT_ne
    obtain ⟨xP, uP, huP, hxP, hyP⟩ :=
      sys.exists_poly_ker_of_mem_inf_ne_zero hx_ne hxV hxT
    exact (ne_of_lt (sys.rank_rosenbrockMatrix_lt_of_poly_ker huP hxP hyP z₀)) hz₀
  · obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hBD_ne
    obtain ⟨hB, hD⟩ := (sys.mem_ker_fromRows_B_D_iff).mp hu₀_mem
    let uP := constPolyVec u₀
    have huP_ne : uP ≠ 0 := by
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hu₀_ne
      intro h0
      have hval := congrArg (fun q : ℝ[X] ↦ q.coeff 0) (congrFun h0 l)
      simp only [uP, constPolyVec, Polynomial.coeff_C_zero, Pi.zero_apply,
        Polynomial.coeff_zero] at hval
      exact hl hval
    have hxP : sys.statePencil *ᵥ (0 : Fin n → ℝ[X]) + mapPolyC sys.B *ᵥ uP = 0 := by
      rw [Matrix.mulVec_zero, zero_add, mapPolyC_mulVec_constPolyVec, hB, constPolyVec_zero]
    have hyP : mapPolyC sys.C *ᵥ (0 : Fin n → ℝ[X]) + mapPolyC sys.D *ᵥ uP = 0 := by
      rw [Matrix.mulVec_zero, zero_add, mapPolyC_mulVec_constPolyVec, hD, constPolyVec_zero]
    exact (ne_of_lt (sys.rank_rosenbrockMatrix_lt_of_poly_ker huP_ne hxP hyP z₀)) hz₀

/-- Spectral Rosenbrock pencil characterization of classical left invertibility: `Σ` is left
invertible if and only if `∃ z : ℂ, (sys.rosenbrockMatrix z).rank = n + m`. -/
theorem isLeftInvertible_iff_exists_rosenbrock_rank (sys : LinearSystem n m p) :
    sys.IsLeftInvertible ↔ ∃ z : ℂ, (sys.rosenbrockMatrix z).rank = n + m :=
  ⟨sys.exists_rosenbrock_rank_of_isLeftInvertible, sys.isLeftInvertible_of_exists_rosenbrock_rank⟩

/-- Full four-way equivalence of classical left invertibility via trajectory injectivity,
geometric invariant subspaces, finite-horizon Markov response rank increments, and the Rosenbrock
system pencil. -/
theorem isLeftInvertible_tfae (sys : LinearSystem n m p) :
    List.TFAE
      [sys.IsLeftInvertible,
       sys.weaklyUnobsSubspace ⊓ sys.stronglyReachSubspace = ⊥ ∧
         LinearMap.ker (Matrix.fromRows sys.B sys.D).mulVecLin = ⊥,
       ∃ N > 0, (sys.respMatrix N).rank - (sys.respMatrix (N - 1)).rank = m,
       ∃ z : ℂ, (sys.rosenbrockMatrix z).rank = n + m] := by
  tfae_have 1 ↔ 2 := sys.isLeftInvertible_iff_geom
  tfae_have 1 ↔ 3 := sys.isLeftInvertible_iff_exists_rank_sub
  tfae_have 1 ↔ 4 := sys.isLeftInvertible_iff_exists_rosenbrock_rank
  tfae_finish

/-- A discrete-time linear system with strictly fewer outputs than inputs (`p < m`) is never
classically left invertible. -/
theorem not_isLeftInvertible_of_lt {sys : LinearSystem n m p} (hpm : p < m) :
    ¬ sys.IsLeftInvertible := by
  intro hinv
  obtain ⟨z, hz⟩ := (sys.isLeftInvertible_iff_exists_rosenbrock_rank).mp hinv
  have hle := sys.rank_rosenbrockMatrix_le_add_output z
  omega

end LinearSystem

end Papers.arxiv_2403_20294
