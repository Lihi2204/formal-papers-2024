module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin Lee, Sofía González-García,
Zheng Zhang, Haewon Jeong, "Coded Computing Meets Quantum Circuit Simulation:
Coded Parallel Tensor Network Contraction Algorithm", arXiv:2405.13946 (v1),
https://arxiv.org/abs/2405.13946v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_13946/README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Distributed Coded Computing, Resilience, Naive Replication, and Polynomial Codes

This module formalizes the master-worker coded computing model, $f$-resilience, the naive
replication strategy with its exact resilience threshold $N(f + 1)$, the polynomial coded
computing scheme via Lagrange interpolation with resilience threshold $d + f + 1$, and the
coding gain formula $\Delta = N(f + 1) - (d + f + 1) = (N - 1)(f + 1) - d$ from Sections III
and IV of Lee, González-García, Zhang, and Jeong (arXiv:2405.13946v1).

## Main declarations

* `Papers.arxiv_2405_13946.DistributedCodingScheme`: master-worker distributed coding scheme
  with `numWorkers` workers, target function `target`, per-worker evaluation map `workerEval`,
  and master decoder `decode` depending only on the outputs of surviving workers
  (`decode_congr`).
* `Papers.arxiv_2405_13946.DistributedCodingScheme.IsResilient`: $f$-resilience of a
  distributed coding scheme against up to $f$ arbitrary worker failures.
* `Papers.arxiv_2405_13946.naiveReplicationWorkers`: the $f$-resilient worker count $N(f + 1)$
  of naive $(f + 1)$-way replication across $N$ slices.
* `Papers.arxiv_2405_13946.naiveReplicationScheme`: the explicit $(f + 1)$-way naive
  replication coding scheme for summing $N$ slice contractions.
* `Papers.arxiv_2405_13946.naiveReplicationScheme_isResilient`: proof that
  `naiveReplicationScheme N f M` is $f$-resilient.
* `Papers.arxiv_2405_13946.not_isResilient_replication_of_lt`: sharpness of the $N(f + 1)$
  replication threshold showing that no uncoded replication scheme with fewer than $N(f + 1)$
  workers is $f$-resilient over a nontrivial additive commutative monoid.
* `Papers.arxiv_2405_13946.lagrange_interpolate_eq_of_natDegree_le`,
  `Papers.arxiv_2405_13946.coeff_lagrange_interpolate_eq_of_natDegree_le`, and
  `Papers.arxiv_2405_13946.sum_coeff_lagrange_interpolate_eq_of_natDegree_le`: recovery of a
  polynomial of degree at most $d$ and its coefficients from its evaluations on any set of at
  least $d + 1$ distinct points via `Lagrange.interpolate`.
* `Papers.arxiv_2405_13946.polyCodeResilientNumber`: the $f$-resilient worker count
  $d + f + 1$ of a polynomial code of degree $d$.
* `Papers.arxiv_2405_13946.polynomialCodingScheme` and
  `Papers.arxiv_2405_13946.polynomialCodingScheme_isResilient`: general polynomial coded
  computing scheme and proof of its $f$-resilience via Lagrange interpolation.
* `Papers.arxiv_2405_13946.singleCoeffPolyCodingScheme` and
  `Papers.arxiv_2405_13946.sumCoeffPolyCodingScheme`: specializations extracting a single
  target degree coefficient (Section IV-A) or a sum of target degree coefficients
  (Section IV-B).
* `Papers.arxiv_2405_13946.codingGain` and `Papers.arxiv_2405_13946.codingGain_eq`: the
  worker count reduction $\Delta = N(f + 1) - (d + f + 1) = (N - 1)(f + 1) - d$ over naive
  replication.

## Source correspondence

* Section III (`new_system_problem.tex`, lines 11–29): master-worker system
  model, $f$-resilient number, and naive replication threshold $N(f + 1)$
  (`DistributedCodingScheme`, `DistributedCodingScheme.IsResilient`,
  `naiveReplicationWorkers`, `naiveReplicationScheme`, `naiveReplicationScheme_isResilient`,
  `not_isResilient_replication_of_lt`).
* Section IV introduction (`results.tex`, lines 1–10, Eq. (5) `\label{eq:gain}`): polynomial
  interpolation recovery from $d + 1$ surviving workers out of $d + f + 1$ and coding gain
  $\Delta = N(f + 1) - (d + f + 1) = (N - 1)(f + 1) - d$
  (`lagrange_interpolate_eq_of_natDegree_le`,
  `coeff_lagrange_interpolate_eq_of_natDegree_le`,
  `sum_coeff_lagrange_interpolate_eq_of_natDegree_le`, `polyCodeResilientNumber`,
  `polynomialCodingScheme`, `polynomialCodingScheme_isResilient`, `codingGain`, `codingGain_eq`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_13946

open Polynomial

public section

/-! ### 1. Distributed Master-Worker Coding Scheme and $f$-Resilience -/

/-- A master-worker distributed coding scheme for computing `target : Input → Output` across
`numWorkers` workers. Each worker `w : Fin numWorkers` computes `workerEval x w`, and when a
subset `S : Finset (Fin numWorkers)` of workers survives, the master node applies `decode S`
to the worker responses. The congruence law `decode_congr` enforces that failed workers outside
`S` provide no partial information to the master decoder. -/
structure DistributedCodingScheme (Input Output : Type*) where
  /-- Total number of worker nodes in the distributed system. -/
  numWorkers : ℕ
  /-- Desired final computation result on a given input. -/
  target : Input → Output
  /-- Task evaluation assigned to each worker node `w : Fin numWorkers`. -/
  workerEval : Input → Fin numWorkers → Output
  /-- Master recovery procedure from the set `S` of surviving workers and worker outputs. -/
  decode : Finset (Fin numWorkers) → (Fin numWorkers → Output) → Output
  /-- The master decoder depends only on the outputs of the surviving workers `w ∈ S`. -/
  decode_congr :
    ∀ (S : Finset (Fin numWorkers)) (r₁ r₂ : Fin numWorkers → Output),
      (∀ w ∈ S, r₁ w = r₂ w) → decode S r₁ = decode S r₂

section Resilience

variable {Input Output : Type*}

/-- A distributed coding scheme `C` is $f$-resilient if the master recovers `C.target x`
from any surviving worker subset `S` of cardinality at least `C.numWorkers - f` (i.e., after
at most `f` arbitrary worker failures). -/
def DistributedCodingScheme.IsResilient
    (f : ℕ) (C : DistributedCodingScheme Input Output) : Prop :=
  ∀ (x : Input) (S : Finset (Fin C.numWorkers)),
    C.numWorkers - f ≤ S.card → C.decode S (C.workerEval x) = C.target x

/-- Definitional expansion of `DistributedCodingScheme.IsResilient`. -/
theorem DistributedCodingScheme.isResilient_def
    (f : ℕ) (C : DistributedCodingScheme Input Output) :
    C.IsResilient f =
      ∀ (x : Input) (S : Finset (Fin C.numWorkers)),
        C.numWorkers - f ≤ S.card → C.decode S (C.workerEval x) = C.target x := by
  rw [DistributedCodingScheme.IsResilient]

@[simp, grind =]
theorem DistributedCodingScheme.isResilient_iff
    (f : ℕ) (C : DistributedCodingScheme Input Output) :
    C.IsResilient f ↔
      ∀ (x : Input) (S : Finset (Fin C.numWorkers)),
        C.numWorkers - f ≤ S.card → C.decode S (C.workerEval x) = C.target x := by
  rw [DistributedCodingScheme.IsResilient]

/-- Equivalent characterization of $f$-resilience in terms of arbitrary sets `Failed` of at most
`f` failed workers (without natural-number subtraction). -/
theorem DistributedCodingScheme.isResilient_iff_failed_card_le
    (f : ℕ) (C : DistributedCodingScheme Input Output) :
    C.IsResilient f ↔
      ∀ (x : Input) (Failed : Finset (Fin C.numWorkers)),
        Failed.card ≤ f → C.decode Failedᶜ (C.workerEval x) = C.target x := by
  rw [DistributedCodingScheme.isResilient_iff]
  constructor
  · intro h x Failed hF
    refine h x Failedᶜ ?_
    have hcard : Failedᶜ.card = C.numWorkers - Failed.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro h x S hS
    have hF : Sᶜ.card ≤ f := by
      have hcard : Sᶜ.card = C.numWorkers - S.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      omega
    simpa [compl_compl] using h x Sᶜ hF

/-- An $f$-resilient coding scheme recovers the target output from any surviving worker set `S`
of cardinality at least `C.numWorkers - f`. -/
theorem DistributedCodingScheme.IsResilient.decode_eq
    {C : DistributedCodingScheme Input Output} {f : ℕ} (hC : C.IsResilient f)
    (x : Input) {S : Finset (Fin C.numWorkers)} (hS : C.numWorkers - f ≤ S.card) :
    C.decode S (C.workerEval x) = C.target x :=
  hC x S hS

/-- Monotonicity of resilience: a scheme resilient to $f_2$ failures is resilient to any smaller
number $f_1 \le f_2$ of failures. -/
theorem DistributedCodingScheme.IsResilient.mono
    {C : DistributedCodingScheme Input Output} {f₁ f₂ : ℕ}
    (hf : f₁ ≤ f₂) (hC : C.IsResilient f₂) : C.IsResilient f₁ := by
  intro x S hS
  exact hC x S ((Nat.sub_le_sub_left hf C.numWorkers).trans hS)

end Resilience

/-! ### 2. Naive Replication Coding Scheme and $f$-Resilient Number $N(f + 1)$ -/

/-- The $f$-resilient worker count $N(f + 1)$ required by the naive replication strategy that
assigns $f + 1$ replica workers to each of the $N$ sliced subproblems. -/
def naiveReplicationWorkers (N f : ℕ) : ℕ :=
  N * (f + 1)

/-- Definitional expansion of `naiveReplicationWorkers`. -/
theorem naiveReplicationWorkers_def (N f : ℕ) :
    naiveReplicationWorkers N f = N * (f + 1) := by
  rw [naiveReplicationWorkers]

/-- The slice index in `Fin N` assigned to worker `w : Fin (N * (f + 1))` under $(f + 1)$-way
naive replication, defined via the canonical product equivalence
`finProdFinEquiv : Fin N × Fin (f + 1) ≃ Fin (N * (f + 1))`. -/
def replicaSlice (N f : ℕ) (w : Fin (N * (f + 1))) : Fin N :=
  (finProdFinEquiv.symm w).1

/-- Definitional expansion of `replicaSlice`. -/
theorem replicaSlice_def (N f : ℕ) (w : Fin (N * (f + 1))) :
    replicaSlice N f w = (finProdFinEquiv.symm w).1 := by
  rw [replicaSlice]

@[simp, grind =]
theorem replicaSlice_finProdFinEquiv (N f : ℕ) (s : Fin N) (r : Fin (f + 1)) :
    replicaSlice N f (finProdFinEquiv (s, r)) = s := by
  simp [replicaSlice]

section NaiveReplication

/-- The naive $(f + 1)$-way replication coding scheme across $N$ slices valued in an additive
commutative monoid `M`: each slice `s : Fin N` is evaluated by $f + 1$ dedicated replica workers
`finProdFinEquiv (s, r)` (`r : Fin (f + 1)`), and the master sums one surviving replica output
for each slice `s`. -/
@[expose] noncomputable def naiveReplicationScheme (N f : ℕ) (M : Type*) [AddCommMonoid M] :
    DistributedCodingScheme (Fin N → M) M where
  numWorkers := N * (f + 1)
  target σ := ∑ s : Fin N, σ s
  workerEval σ w := σ (replicaSlice N f w)
  decode S r :=
    ∑ s : Fin N,
      if h : ∃ k : Fin (f + 1), finProdFinEquiv (s, k) ∈ S then
        r (finProdFinEquiv (s, h.choose))
      else 0
  decode_congr S r₁ r₂ hr := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with h
    · exact hr _ h.choose_spec
    · rfl

@[simp, grind =]
theorem naiveReplicationScheme_numWorkers (N f : ℕ) (M : Type*) [AddCommMonoid M] :
    (naiveReplicationScheme N f M).numWorkers = naiveReplicationWorkers N f := by
  rw [naiveReplicationWorkers_def]; rfl

@[simp, grind =]
theorem naiveReplicationScheme_target (N f : ℕ) (M : Type*) [AddCommMonoid M] (σ : Fin N → M) :
    (naiveReplicationScheme N f M).target σ = ∑ s : Fin N, σ s :=
  rfl

@[simp, grind =]
theorem naiveReplicationScheme_workerEval
    (N f : ℕ) (M : Type*) [AddCommMonoid M] (σ : Fin N → M) (w : Fin (N * (f + 1))) :
    (naiveReplicationScheme N f M).workerEval σ w = σ (replicaSlice N f w) :=
  rfl

/-- When at least $N(f + 1) - f$ out of $N(f + 1)$ workers survive (at most $f$ failures),
every slice `s : Fin N` has at least one surviving replica worker `finProdFinEquiv (s, r) ∈ S`. -/
theorem exists_surviving_replica_of_card_ge {N f : ℕ}
    {S : Finset (Fin (N * (f + 1)))} (hS : N * (f + 1) - f ≤ S.card) (s : Fin N) :
    ∃ r : Fin (f + 1), finProdFinEquiv (s, r) ∈ S := by
  by_contra h
  push Not at h
  let emb : Fin (f + 1) ↪ Fin (N * (f + 1)) :=
    ⟨fun r ↦ finProdFinEquiv (s, r), fun r₁ r₂ hr ↦ by
      have hpair : (s, r₁) = (s, r₂) := finProdFinEquiv.injective hr
      exact Prod.mk.inj hpair |>.2⟩
  let T : Finset (Fin (N * (f + 1))) := Finset.univ.map emb
  have hTcard : T.card = f + 1 := by
    simp [T]
  have hsub : S ⊆ Tᶜ := by
    intro w hw
    rw [Finset.mem_compl, Finset.mem_map]
    rintro ⟨r, _, rfl⟩
    exact h r hw
  have hle : S.card ≤ (Tᶜ).card := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin, hTcard] at hle
  have hN : 1 ≤ N := s.pos
  have hmul : 1 * (f + 1) ≤ N * (f + 1) := Nat.mul_le_mul_right (f + 1) hN
  omega

/-- The naive $(f + 1)$-way replication coding scheme with $N(f + 1)$ workers is $f$-resilient. -/
theorem naiveReplicationScheme_isResilient (N f : ℕ) (M : Type*) [AddCommMonoid M] :
    (naiveReplicationScheme N f M).IsResilient f := by
  intro σ S hS
  dsimp only [naiveReplicationScheme] at S hS ⊢
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hex : ∃ k : Fin (f + 1), finProdFinEquiv (s, k) ∈ S :=
    exists_surviving_replica_of_card_ge hS s
  rw [dite_eq_left hex, replicaSlice_finProdFinEquiv]

/-- Pigeonhole bound for slice replication: if fewer than $N(f + 1)$ workers are assigned to $N$
slices via `assign : Fin W → Fin N`, at least one slice `s : Fin N` is assigned at most $f$
workers. -/
theorem exists_fiber_card_le_of_lt_mul {W N f : ℕ} (hW : W < N * (f + 1))
    (assign : Fin W → Fin N) :
    ∃ s : Fin N, (Finset.univ.filter (fun w : Fin W ↦ assign w = s)).card ≤ f := by
  by_contra h
  push Not at h
  have hsum :
      N * (f + 1) ≤
        ∑ s : Fin N, (Finset.univ.filter (fun w : Fin W ↦ assign w = s)).card := by
    calc
      N * (f + 1) = ∑ _s : Fin N, (f + 1) := by
        simp [Finset.sum_const, Finset.card_univ]
      _ ≤ ∑ s : Fin N, (Finset.univ.filter (fun w : Fin W ↦ assign w = s)).card :=
        Finset.sum_le_sum fun s _ ↦ h s
  have hcard :
      (∑ s : Fin N, (Finset.univ.filter (fun w : Fin W ↦ assign w = s)).card) = W := by
    have hfib :=
      Finset.card_eq_sum_card_fiberwise
        (f := assign) (s := (Finset.univ : Finset (Fin W))) (t := (Finset.univ : Finset (Fin N)))
        (fun w _ ↦ Finset.mem_univ (assign w))
    simpa using hfib.symm
  omega

/-- Sharpness of the $N(f + 1)$ naive replication threshold: over any nontrivial additive
commutative monoid `M`, no uncoded replication scheme assigning each worker `w` to a single slice
`assign w : Fin N` with fewer than $N(f + 1)$ total workers can be $f$-resilient. -/
theorem not_isResilient_replication_of_lt {N f : ℕ} {M : Type*} [AddCommMonoid M] [Nontrivial M]
    (C : DistributedCodingScheme (Fin N → M) M) (hW : C.numWorkers < N * (f + 1))
    (assign : Fin C.numWorkers → Fin N)
    (htarget : ∀ σ : Fin N → M, C.target σ = ∑ s : Fin N, σ s)
    (heval : ∀ (σ : Fin N → M) (w : Fin C.numWorkers), C.workerEval σ w = σ (assign w)) :
    ¬ C.IsResilient f := by
  intro hres
  obtain ⟨s₀, hs₀⟩ := exists_fiber_card_le_of_lt_mul hW assign
  let F : Finset (Fin C.numWorkers) :=
    Finset.univ.filter (fun w : Fin C.numWorkers ↦ assign w = s₀)
  let S : Finset (Fin C.numWorkers) := Fᶜ
  have hScard : C.numWorkers - f ≤ S.card := by
    have hF : F.card ≤ f := hs₀
    have hcompl : S.card = C.numWorkers - F.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let σ₁ : Fin N → M := fun _ ↦ 0
  let σ₂ : Fin N → M := fun s ↦ if s = s₀ then m else 0
  have hcongr : C.decode S (C.workerEval σ₁) = C.decode S (C.workerEval σ₂) := by
    refine C.decode_congr S _ _ fun w hw ↦ ?_
    have hw' : assign w ≠ s₀ := by
      simpa [S, F] using hw
    simp [heval, σ₁, σ₂, hw']
  have hdec₁ : C.decode S (C.workerEval σ₁) = 0 := by
    rw [hres σ₁ S hScard, htarget σ₁]
    simp [σ₁]
  have hdec₂ : C.decode S (C.workerEval σ₂) = m := by
    rw [hres σ₂ S hScard, htarget σ₂]
    simp [σ₂]
  exact hm (hdec₁.symm.trans hcongr |>.trans hdec₂).symm

end NaiveReplication

/-! ### 3. Polynomial Coded Computing via Lagrange Interpolation -/

section PolynomialInterpolation

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- Any polynomial `P : F[X]` of degree at most `d` is uniquely reconstructed by Lagrange
interpolation `Lagrange.interpolate S v` from its evaluations on any subset `S` of at least
`d + 1` nodes on which the evaluation point map `v : ι → F` is injective. -/
theorem lagrange_interpolate_eq_of_natDegree_le
    {S : Finset ι} {v : ι → F} (hv : Set.InjOn v S) {P : F[X]} {d : ℕ}
    (hdeg : P.natDegree ≤ d) (hcard : d + 1 ≤ S.card) :
    Lagrange.interpolate S v (fun i ↦ P.eval (v i)) = P := by
  refine (Lagrange.eq_interpolate hv ?_).symm
  have hlt : d < S.card := Nat.lt_of_succ_le hcard
  exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg)).trans_lt
    (WithBot.coe_lt_coe.mpr hlt)

/-- Coefficient recovery via Lagrange interpolation: for any polynomial `P : F[X]` of degree at
most `d` and any set `S` of at least `d + 1` distinct evaluation points, the `k`-th coefficient of
the Lagrange interpolant equals `P.coeff k`. -/
theorem coeff_lagrange_interpolate_eq_of_natDegree_le
    {S : Finset ι} {v : ι → F} (hv : Set.InjOn v S) {P : F[X]} {d : ℕ}
    (hdeg : P.natDegree ≤ d) (hcard : d + 1 ≤ S.card) (k : ℕ) :
    (Lagrange.interpolate S v (fun i ↦ P.eval (v i))).coeff k = P.coeff k := by
  rw [lagrange_interpolate_eq_of_natDegree_le hv hdeg hcard]

/-- Multi-coefficient sum recovery via Lagrange interpolation: for any polynomial `P : F[X]` of
degree at most `d` and any set `S` of at least `d + 1` distinct evaluation points, any finite sum
of coefficients of the Lagrange interpolant equals the corresponding sum of coefficients of `P`. -/
theorem sum_coeff_lagrange_interpolate_eq_of_natDegree_le
    {α : Type*} {S : Finset ι} {v : ι → F} (hv : Set.InjOn v S) {P : F[X]} {d : ℕ}
    (hdeg : P.natDegree ≤ d) (hcard : d + 1 ≤ S.card) (t : Finset α) (degMap : α → ℕ) :
    (∑ a ∈ t, (Lagrange.interpolate S v (fun i ↦ P.eval (v i))).coeff (degMap a)) =
      ∑ a ∈ t, P.coeff (degMap a) := by
  rw [lagrange_interpolate_eq_of_natDegree_le hv hdeg hcard]

end PolynomialInterpolation

/-- The $f$-resilient worker count $d + f + 1$ of a polynomial code whose output polynomial has
degree at most $d$. -/
def polyCodeResilientNumber (d f : ℕ) : ℕ :=
  d + f + 1

/-- Definitional expansion of `polyCodeResilientNumber`. -/
theorem polyCodeResilientNumber_def (d f : ℕ) :
    polyCodeResilientNumber d f = d + f + 1 := by
  rw [polyCodeResilientNumber]

section PolynomialCodingScheme

variable {Input : Type*} {F : Type*} [Field F]

/-- General polynomial coded computing scheme with $d + f + 1$ workers: on input `x : Input`,
worker `w : Fin (d + f + 1)` evaluates the encoding polynomial `encodePoly x` at its assigned
evaluation point `v w`, and the master reconstructs the polynomial from the surviving worker set
`S` via `Lagrange.interpolate S v` and applies `extract : F[X] → F`. -/
@[expose] noncomputable def polynomialCodingScheme
    (d f : ℕ) (target : Input → F) (encodePoly : Input → F[X]) (extract : F[X] → F)
    (v : Fin (d + f + 1) → F) : DistributedCodingScheme Input F where
  numWorkers := d + f + 1
  target := target
  workerEval x w := (encodePoly x).eval (v w)
  decode S r := extract (Lagrange.interpolate S v r)
  decode_congr S r₁ r₂ hr := by
    rw [Lagrange.interpolate_eq_of_values_eq_on _ _ hr]

@[simp, grind =]
theorem polynomialCodingScheme_numWorkers
    (d f : ℕ) (target : Input → F) (encodePoly : Input → F[X]) (extract : F[X] → F)
    (v : Fin (d + f + 1) → F) :
    (polynomialCodingScheme d f target encodePoly extract v).numWorkers =
      polyCodeResilientNumber d f := by
  rw [polyCodeResilientNumber_def]; rfl

@[simp, grind =]
theorem polynomialCodingScheme_target
    (d f : ℕ) (target : Input → F) (encodePoly : Input → F[X]) (extract : F[X] → F)
    (v : Fin (d + f + 1) → F) (x : Input) :
    (polynomialCodingScheme d f target encodePoly extract v).target x = target x :=
  rfl

@[simp, grind =]
theorem polynomialCodingScheme_workerEval
    (d f : ℕ) (target : Input → F) (encodePoly : Input → F[X]) (extract : F[X] → F)
    (v : Fin (d + f + 1) → F) (x : Input) (w : Fin (d + f + 1)) :
    (polynomialCodingScheme d f target encodePoly extract v).workerEval x w =
      (encodePoly x).eval (v w) :=
  rfl

@[simp, grind =]
theorem polynomialCodingScheme_decode
    (d f : ℕ) (target : Input → F) (encodePoly : Input → F[X]) (extract : F[X] → F)
    (v : Fin (d + f + 1) → F) (S : Finset (Fin (d + f + 1))) (r : Fin (d + f + 1) → F) :
    (polynomialCodingScheme d f target encodePoly extract v).decode S r =
      extract (Lagrange.interpolate S v r) :=
  rfl

/-- Any polynomial coding scheme with $d + f + 1$ distinct evaluation points `v`, output polynomial
degree at most $d$, and exact extraction `extract (encodePoly x) = target x` is $f$-resilient. -/
theorem polynomialCodingScheme_isResilient
    (d f : ℕ) (target : Input → F) (encodePoly : Input → F[X]) (extract : F[X] → F)
    (v : Fin (d + f + 1) → F) (hv : Function.Injective v)
    (hdeg : ∀ x, (encodePoly x).natDegree ≤ d)
    (hextract : ∀ x, extract (encodePoly x) = target x) :
    (polynomialCodingScheme d f target encodePoly extract v).IsResilient f := by
  intro x S hS
  dsimp only [polynomialCodingScheme] at S hS ⊢
  have hcard : d + 1 ≤ S.card := by
    omega
  rw [lagrange_interpolate_eq_of_natDegree_le hv.injOn (hdeg x) hcard, hextract x]

/-- Polynomial coding scheme extracting a single target degree coefficient `P.coeff targetDeg`. -/
@[expose] noncomputable def singleCoeffPolyCodingScheme
    (d f targetDeg : ℕ) (target : Input → F) (encodePoly : Input → F[X])
    (v : Fin (d + f + 1) → F) : DistributedCodingScheme Input F :=
  polynomialCodingScheme d f target encodePoly (fun P ↦ P.coeff targetDeg) v

/-- Definitional expansion of `singleCoeffPolyCodingScheme`. -/
theorem singleCoeffPolyCodingScheme_def
    (d f targetDeg : ℕ) (target : Input → F) (encodePoly : Input → F[X])
    (v : Fin (d + f + 1) → F) :
    singleCoeffPolyCodingScheme d f targetDeg target encodePoly v =
      polynomialCodingScheme d f target encodePoly (fun P ↦ P.coeff targetDeg) v := by
  rw [singleCoeffPolyCodingScheme]

/-- A single-coefficient polynomial coding scheme is $f$-resilient whenever the evaluation points
`v` are distinct, `(encodePoly x).natDegree ≤ d`, and the coefficient of degree `targetDeg` equals
`target x`. -/
theorem singleCoeffPolyCodingScheme_isResilient
    (d f targetDeg : ℕ) (target : Input → F) (encodePoly : Input → F[X])
    (v : Fin (d + f + 1) → F) (hv : Function.Injective v)
    (hdeg : ∀ x, (encodePoly x).natDegree ≤ d)
    (hcoeff : ∀ x, (encodePoly x).coeff targetDeg = target x) :
    (singleCoeffPolyCodingScheme d f targetDeg target encodePoly v).IsResilient f :=
  polynomialCodingScheme_isResilient d f target encodePoly (fun P ↦ P.coeff targetDeg) v
    hv hdeg hcoeff

/-- Polynomial coding scheme extracting a finite sum of target degree coefficients
`∑ s : α, P.coeff (targetDeg s)`. -/
@[expose] noncomputable def sumCoeffPolyCodingScheme
    {α : Type*} [Fintype α] (d f : ℕ) (targetDeg : α → ℕ) (target : Input → F)
    (encodePoly : Input → F[X]) (v : Fin (d + f + 1) → F) :
    DistributedCodingScheme Input F :=
  polynomialCodingScheme d f target encodePoly (fun P ↦ ∑ s : α, P.coeff (targetDeg s)) v

/-- Definitional expansion of `sumCoeffPolyCodingScheme`. -/
theorem sumCoeffPolyCodingScheme_def
    {α : Type*} [Fintype α] (d f : ℕ) (targetDeg : α → ℕ) (target : Input → F)
    (encodePoly : Input → F[X]) (v : Fin (d + f + 1) → F) :
    sumCoeffPolyCodingScheme d f targetDeg target encodePoly v =
      polynomialCodingScheme d f target encodePoly (fun P ↦ ∑ s : α, P.coeff (targetDeg s)) v := by
  rw [sumCoeffPolyCodingScheme]

/-- A multi-coefficient sum polynomial coding scheme is $f$-resilient whenever the evaluation
points `v` are distinct, `(encodePoly x).natDegree ≤ d`, and the sum of coefficients over
`targetDeg` equals `target x`. -/
theorem sumCoeffPolyCodingScheme_isResilient
    {α : Type*} [Fintype α] (d f : ℕ) (targetDeg : α → ℕ) (target : Input → F)
    (encodePoly : Input → F[X]) (v : Fin (d + f + 1) → F) (hv : Function.Injective v)
    (hdeg : ∀ x, (encodePoly x).natDegree ≤ d)
    (hcoeff : ∀ x, (∑ s : α, (encodePoly x).coeff (targetDeg s)) = target x) :
    (sumCoeffPolyCodingScheme d f targetDeg target encodePoly v).IsResilient f :=
  polynomialCodingScheme_isResilient d f target encodePoly
    (fun P ↦ ∑ s : α, P.coeff (targetDeg s)) v hv hdeg hcoeff

/-- Existence of an injective evaluation-point vector `v : Fin m → F` over any infinite
field `F`. -/
theorem exists_injective_of_infinite (F : Type*) [Infinite F] (m : ℕ) :
    ∃ v : Fin m → F, Function.Injective v :=
  ⟨fun i ↦ Infinite.natEmbedding F i.1, fun _ _ hij ↦
    Fin.ext ((Infinite.natEmbedding F).injective hij)⟩

/-- Existence of an injective evaluation-point vector `v : Fin m → F` over any finite field `F`
of cardinality at least `m`. -/
theorem exists_injective_of_card_le (F : Type*) [Fintype F] {m : ℕ} (hm : m ≤ Fintype.card F) :
    ∃ v : Fin m → F, Function.Injective v := by
  have hle : Fintype.card (Fin m) ≤ Fintype.card F := by simpa using hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨e, e.injective⟩

/-- Over any infinite field `F`, there exists a $f$-resilient single-coefficient polynomial coding
scheme with $d + f + 1$ workers whenever the encoded polynomial has degree at most $d$ and
extracts `target x` at coefficient `targetDeg`. -/
theorem exists_singleCoeffPolyCodingScheme_isResilient
    [Infinite F] (d f targetDeg : ℕ) (target : Input → F) (encodePoly : Input → F[X])
    (hdeg : ∀ x, (encodePoly x).natDegree ≤ d)
    (hcoeff : ∀ x, (encodePoly x).coeff targetDeg = target x) :
    ∃ C : DistributedCodingScheme Input F,
      C.numWorkers = polyCodeResilientNumber d f ∧
      C.target = target ∧
      C.IsResilient f := by
  obtain ⟨v, hv⟩ := exists_injective_of_infinite F (d + f + 1)
  exact ⟨singleCoeffPolyCodingScheme d f targetDeg target encodePoly v,
    by rw [singleCoeffPolyCodingScheme_def, polynomialCodingScheme_numWorkers], rfl,
    singleCoeffPolyCodingScheme_isResilient d f targetDeg target encodePoly v hv hdeg
      hcoeff⟩

/-- Over any finite field `F` with $\lvert F \rvert \ge d + f + 1$, there exists a
$f$-resilient single-coefficient polynomial coding scheme with $d + f + 1$ workers. -/
theorem exists_singleCoeffPolyCodingScheme_isResilient_of_card_le
    [Fintype F] (d f : ℕ) (hcard : d + f + 1 ≤ Fintype.card F)
    (targetDeg : ℕ) (target : Input → F) (encodePoly : Input → F[X])
    (hdeg : ∀ x, (encodePoly x).natDegree ≤ d)
    (hcoeff : ∀ x, (encodePoly x).coeff targetDeg = target x) :
    ∃ C : DistributedCodingScheme Input F,
      C.numWorkers = polyCodeResilientNumber d f ∧
      C.target = target ∧
      C.IsResilient f := by
  obtain ⟨v, hv⟩ := exists_injective_of_card_le F hcard
  exact ⟨singleCoeffPolyCodingScheme d f targetDeg target encodePoly v,
    by rw [singleCoeffPolyCodingScheme_def, polynomialCodingScheme_numWorkers], rfl,
    singleCoeffPolyCodingScheme_isResilient d f targetDeg target encodePoly v hv hdeg
      hcoeff⟩

/-- Over any infinite field `F`, there exists a $f$-resilient multi-coefficient sum polynomial
coding scheme with $d + f + 1$ workers. -/
theorem exists_sumCoeffPolyCodingScheme_isResilient
    [Infinite F] {α : Type*} [Fintype α] (d f : ℕ) (targetDeg : α → ℕ)
    (target : Input → F) (encodePoly : Input → F[X])
    (hdeg : ∀ x, (encodePoly x).natDegree ≤ d)
    (hcoeff : ∀ x, (∑ s : α, (encodePoly x).coeff (targetDeg s)) = target x) :
    ∃ C : DistributedCodingScheme Input F,
      C.numWorkers = polyCodeResilientNumber d f ∧
      C.target = target ∧
      C.IsResilient f := by
  obtain ⟨v, hv⟩ := exists_injective_of_infinite F (d + f + 1)
  exact ⟨sumCoeffPolyCodingScheme d f targetDeg target encodePoly v,
    by rw [sumCoeffPolyCodingScheme_def, polynomialCodingScheme_numWorkers], rfl,
    sumCoeffPolyCodingScheme_isResilient d f targetDeg target encodePoly v hv hdeg
      hcoeff⟩

/-- Over any finite field `F` with $\lvert F \rvert \ge d + f + 1$, there exists a
$f$-resilient multi-coefficient sum polynomial coding scheme with $d + f + 1$ workers. -/
theorem exists_sumCoeffPolyCodingScheme_isResilient_of_card_le
    [Fintype F] {α : Type*} [Fintype α] (d f : ℕ) (hcard : d + f + 1 ≤ Fintype.card F)
    (targetDeg : α → ℕ) (target : Input → F) (encodePoly : Input → F[X])
    (hdeg : ∀ x, (encodePoly x).natDegree ≤ d)
    (hcoeff : ∀ x, (∑ s : α, (encodePoly x).coeff (targetDeg s)) = target x) :
    ∃ C : DistributedCodingScheme Input F,
      C.numWorkers = polyCodeResilientNumber d f ∧
      C.target = target ∧
      C.IsResilient f := by
  obtain ⟨v, hv⟩ := exists_injective_of_card_le F hcard
  exact ⟨sumCoeffPolyCodingScheme d f targetDeg target encodePoly v,
    by rw [sumCoeffPolyCodingScheme_def, polynomialCodingScheme_numWorkers], rfl,
    sumCoeffPolyCodingScheme_isResilient d f targetDeg target encodePoly v hv hdeg
      hcoeff⟩

end PolynomialCodingScheme

/-! ### 4. Coding Gain over Naive Replication -/

/-- The worker count gain $\Delta = N(f + 1) - (d + f + 1)$ of a polynomial code of degree $d$
compared to naive $(f + 1)$-way replication across $N$ slices for $f$ worker failures. -/
def codingGain (N f d : ℤ) : ℤ :=
  N * (f + 1) - (d + f + 1)

/-- Definitional expansion of `codingGain`. -/
theorem codingGain_def (N f d : ℤ) :
    codingGain N f d = N * (f + 1) - (d + f + 1) := by
  rw [codingGain]

/-- Algebraic rearrangement of the coding gain:
$\Delta = N(f + 1) - (d + f + 1) = (N - 1)(f + 1) - d$. -/
@[simp, grind =]
theorem codingGain_eq (N f d : ℤ) :
    codingGain N f d = (N - 1) * (f + 1) - d := by
  rw [codingGain_def]
  ring

/-- The coding gain on natural number parameters equals the difference between the naive
replication worker count `naiveReplicationWorkers N f` and the polynomial code resilient number
`polyCodeResilientNumber d f`. -/
theorem codingGain_natCast (N f d : ℕ) :
    codingGain N f d =
      (naiveReplicationWorkers N f : ℤ) - (polyCodeResilientNumber d f : ℤ) := by
  simp only [codingGain_eq, naiveReplicationWorkers_def, polyCodeResilientNumber_def,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- A polynomial code of degree $d$ requires strictly fewer workers than naive replication across
$N$ slices against $f$ failures if and only if $d < (N - 1)(f + 1)$. -/
theorem codingGain_pos_iff (N f d : ℤ) :
    0 < codingGain N f d ↔ d < (N - 1) * (f + 1) := by
  rw [codingGain_eq, sub_pos]

end

end Papers.arxiv_2405_13946
