module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.DFOModel

/-!
# Randomized Batch DFO Executions and Coupled Traces

Formalization of multi-round uniform-batch randomized DFO executions (`BatchDFOExecution`) and
realization-coupled DFO traces (`BatchDFOTrace`), built on `Papers.arxiv_2405_16126.DFOModel`.

## Main declarations

- `Papers.arxiv_2405_16126.LocalGradClosure`: reflexive-transitive closure of local gradient
  calls with exact call counter.
- `Papers.arxiv_2405_16126.BatchDFORoundStep`: single randomized DFO communication round
  (client-to-server, server-to-client, or bidirectional) with participating batch `S`.
- `Papers.arxiv_2405_16126.BatchDFOExecution`: $R$-round randomized uniform-batch DFO execution
  recording local memories and gradient call counts across outcomes, with `totalGrads` and `congr`.
- `Papers.arxiv_2405_16126.BatchDFOTrace`: `DFOTrace` coupled to a fixed batch realization `ω`,
  with `toDFOTrace` and `comm_eq_sum`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Appendix D (`\label{dfn:oracles}`, lines 1441–1475).
- Appendix E.2 (`\label{lem:coordinate}`, lines 1630–1667).
- Appendix F (`\label{lem:lower-scsc-000}`, lines 1711–1890).

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Randomized Batch DFO Execution and Coupled Trace Models -/

section RandomizedBatchTrace

private theorem filter_fin_lt_succ {R r : ℕ} (hlt : r < R) :
    Finset.univ.filter (fun k : Fin R ↦ k.val < r + 1) =
      insert ⟨r, hlt⟩ (Finset.univ.filter (fun k : Fin R ↦ k.val < r)) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  refine ⟨fun hk ↦ ?_, ?_⟩
  · by_cases he : k.val = r
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)
  · rintro (rfl | hk); · dsimp; omega
    · omega

/-- Reflexive-transitive closure of local gradient calls with exact call counter `c : ℕ`. -/
inductive LocalGradClosure {n d : ℕ}
    (gradX gradY : Fin n → Vec d → Vec d → Vec d) :
    DFOMemory n d → DFOMemory n d → ℕ → Prop
  | refl (M : DFOMemory n d) : LocalGradClosure gradX gradY M M 0
  | step {M₁ M₂ : DFOMemory n d} {c : ℕ} (i : Fin n) (x' y' : Vec d)
      (hx : x' ∈ M₂.memX i) (hy : y' ∈ M₂.memY i) :
      LocalGradClosure gradX gradY M₁ M₂ c →
      LocalGradClosure gradX gradY M₁ (M₂.localGradCall gradX gradY i x' y') (c + 1)

/-- One randomized DFO communication round with participating client batch `S`: either
client-to-server, server-to-client, or bidirectional (`serverToClient → local* → clientToServer`),
each followed by arbitrarily many local gradient calls. -/
inductive BatchDFORoundStep {n d : ℕ} (hn : 0 < n)
    (gradX gradY : Fin n → Vec d → Vec d → Vec d)
    (S : Finset (Fin n)) : DFOMemory n d → DFOMemory n d → ℕ → Prop
  | clientToServer {M M' : DFOMemory n d} {c : ℕ} :
      LocalGradClosure gradX gradY (M.commClientToServer hn S) M' c →
      BatchDFORoundStep hn gradX gradY S M M' c
  | serverToClient {M M' : DFOMemory n d} {c : ℕ} :
      LocalGradClosure gradX gradY (M.commServerToClient hn S) M' c →
      BatchDFORoundStep hn gradX gradY S M M' c
  | bidirectional {M M₁ M₂ : DFOMemory n d} {c₁ c₂ : ℕ} :
      LocalGradClosure gradX gradY (M.commServerToClient hn S) M₁ c₁ →
      LocalGradClosure gradX gradY (M₁.commClientToServer hn S) M₂ c₂ →
      BatchDFORoundStep hn gradX gradY S M M₂ (c₁ + c₂)

/-- An $R$-round randomized uniform-batch DFO execution with batch sizes `bs : Fin R → ℕ`,
recording local memory states across all rounds and exact local gradient call counts per outcome. -/
structure BatchDFOExecution {n d R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    (gradX gradY : Fin n → Vec d → Vec d → Vec d) where
  /-- Memory configuration after `r` communication rounds for sample outcome `ω`. -/
  mem : (r : ℕ) → r ≤ R → BatchDFOOutcome hn bs → DFOMemory n d
  /-- Number of local gradient calls performed before round `0`. -/
  initGrads : BatchDFOOutcome hn bs → ℕ
  /-- Number of local gradient calls performed during round `r`. -/
  roundGrads : Fin R → BatchDFOOutcome hn bs → ℕ
  /-- Initial memory is reached from `DFOMemory.init` by `initGrads ω` local calls. -/
  hinit : ∀ ω, LocalGradClosure gradX gradY (DFOMemory.init n d)
    (mem 0 (Nat.zero_le R) ω) (initGrads ω)
  /-- Each round `r` transitions via `BatchDFORoundStep` with the sampled batch `(ω r).val`. -/
  hstep : ∀ (r : Fin R) (ω : BatchDFOOutcome hn bs),
    BatchDFORoundStep hn gradX gradY (ω r).val
      (mem r.val (le_of_lt r.isLt) ω) (mem (r.val + 1) r.isLt ω) (roundGrads r ω)

/-- Total local gradient calls executed by a `BatchDFOExecution` on outcome `ω`. -/
def BatchDFOExecution.totalGrads {n d R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gradX gradY : Fin n → Vec d → Vec d → Vec d}
    (exec : BatchDFOExecution hn bs gradX gradY) (ω : BatchDFOOutcome hn bs) : ℕ :=
  exec.initGrads ω + ∑ r : Fin R, exec.roundGrads r ω

/-- Definitional unfolding of `BatchDFOExecution.totalGrads`. -/
theorem BatchDFOExecution.totalGrads_def {n d R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gradX gradY : Fin n → Vec d → Vec d → Vec d}
    (exec : BatchDFOExecution hn bs gradX gradY) (ω : BatchDFOOutcome hn bs) :
    exec.totalGrads ω = exec.initGrads ω + ∑ r : Fin R, exec.roundGrads r ω := rfl

/-- Transport a `BatchDFOExecution` along equalities of oracle functions, preserving `mem` and
`totalGrads` definitionally. -/
def BatchDFOExecution.congr {n d R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gX₁ gX₂ gY₁ gY₂ : Fin n → Vec d → Vec d → Vec d}
    (hX : gX₁ = gX₂) (hY : gY₁ = gY₂)
    (exec : BatchDFOExecution hn bs gX₁ gY₁) : BatchDFOExecution hn bs gX₂ gY₂ where
  mem := exec.mem
  initGrads := exec.initGrads
  roundGrads := exec.roundGrads
  hinit := hX ▸ hY ▸ exec.hinit
  hstep := hX ▸ hY ▸ exec.hstep

/-- A `DFOTrace` coupled to a fixed realization `ω : BatchDFOOutcome hn bs` of $R$ uniform
communication rounds with batch sizes `bs : Fin R → ℕ`: round `r < R` communicates with exact
batch `(ω ⟨r, hlt⟩).val`, interleaved with arbitrary local gradient calls. -/
inductive BatchDFOTrace {n d R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    (gradX gradY : Fin n → Vec d → Vec d → Vec d) (ω : BatchDFOOutcome hn bs) :
    DFOMemory n d → (r : ℕ) → (hr : r ≤ R) → ℕ → ℕ → Prop
  | init : BatchDFOTrace hn bs gradX gradY ω (DFOMemory.init n d) 0 (Nat.zero_le R) 0 0
  | clientToServer {M r hr comm grads} (hlt : r < R) :
      BatchDFOTrace hn bs gradX gradY ω M r hr comm grads →
      BatchDFOTrace hn bs gradX gradY ω (M.commClientToServer hn (ω ⟨r, hlt⟩).val)
        (r + 1) hlt (comm + (ω ⟨r, hlt⟩).val.card) grads
  | serverToClient {M r hr comm grads} (hlt : r < R) :
      BatchDFOTrace hn bs gradX gradY ω M r hr comm grads →
      BatchDFOTrace hn bs gradX gradY ω (M.commServerToClient hn (ω ⟨r, hlt⟩).val)
        (r + 1) hlt (comm + (ω ⟨r, hlt⟩).val.card) grads
  | localCall {M r hr comm grads} (i : Fin n) (x' y' : Vec d)
      (hx : x' ∈ M.memX i) (hy : y' ∈ M.memY i) :
      BatchDFOTrace hn bs gradX gradY ω M r hr comm grads →
      BatchDFOTrace hn bs gradX gradY ω (M.localGradCall gradX gradY i x' y')
        r hr comm (grads + 1)

/-- Every `BatchDFOTrace` is a valid `DFOTrace`. -/
theorem BatchDFOTrace.toDFOTrace {n d R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gradX gradY : Fin n → Vec d → Vec d → Vec d} {ω : BatchDFOOutcome hn bs}
    {M : DFOMemory n d} {r : ℕ} {hr : r ≤ R} {comm grads : ℕ}
    (htr : BatchDFOTrace hn bs gradX gradY ω M r hr comm grads) :
    DFOTrace hn gradX gradY M r comm grads := by
  induction htr with
  | init => exact .init
  | clientToServer hlt _ ih => exact .clientToServer (ω ⟨_, hlt⟩).val ih
  | serverToClient hlt _ ih => exact .serverToClient (ω ⟨_, hlt⟩).val ih
  | localCall i x' y' hx hy _ ih => exact .localCall i x' y' hx hy ih

/-- Total communication complexity of a `BatchDFOTrace` after `R` rounds equals `∑ r, bs r`
whenever `bs r ≤ n`. -/
theorem BatchDFOTrace.comm_eq_sum {n d R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    (hbsn : ∀ r, bs r ≤ n) {gradX gradY : Fin n → Vec d → Vec d → Vec d}
    {ω : BatchDFOOutcome hn bs} {M : DFOMemory n d} {comm grads : ℕ}
    (htr : BatchDFOTrace hn bs gradX gradY ω M R le_rfl comm grads) :
    comm = ∑ r : Fin R, bs r := by
  have hcard : ∀ r : Fin R, (ω r).val.card = bs r := fun r ↦ by
    have hmem : (ω r).val ∈ if bs r < n then
        (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard (bs r) else {Finset.univ} := (ω r).2
    split_ifs at hmem with hlt
    · exact (Finset.mem_powersetCard.mp hmem).2
    · rw [Finset.mem_singleton.mp hmem, Finset.card_univ, Fintype.card_fin]; have := hbsn r; omega
  have haux : ∀ {M' : DFOMemory n d} {r : ℕ} {hr : r ≤ R} {c g : ℕ},
      BatchDFOTrace hn bs gradX gradY ω M' r hr c g →
      c = ∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ k.val < r), bs k := fun h ↦ by
    induction h with
    | init => simp
    | @clientToServer _ r _ _ _ hlt _ ih | @serverToClient _ r _ _ _ hlt _ ih =>
      rw [ih, hcard ⟨r, hlt⟩, filter_fin_lt_succ hlt, Finset.sum_insert (by simp), add_comm]
    | localCall _ _ _ _ _ _ ih => exact ih
  rw [haux htr]; congr 1; ext k; simp

end RandomizedBatchTrace

end Papers.arxiv_2405_16126
