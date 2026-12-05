module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.LoopMonodromy
public import Papers.arxiv_2408_12066.Racetrack
public import Papers.arxiv_2408_12066.RankOneDimers

import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rank-$N$ Dimer Formula on Surfaces, Planar Reduction, and Partition Functions

Formalizes Section IV of Sri Tata, *Rank-$N$ Dimer Models on
Surfaces* (`arXiv:2408.12066v1`):

1. **Twisted Kasteleyn matrix (`twistedKasteleynMatrix`)**: `(nN) × (nN)` block matrix over any
   commutative ring `S` (multigraph-safe via edge-fiber summation), specialization to `N = 1`,
   vertex-sign and `GL_N` connection gauge covariance, and Leibniz expansion over
   `BlowupMatching Γ N` (`det_twistedKasteleynMatrix_eq_sum_blowupMatching`).
2. **Rank-$N$ reference sign (`refSignN`)**: `N`-th power of the rank-1 reference sign factor,
   reduction to `refSign₁`, gauge-fixed evaluation, and vertex-sign gauge transformation.
3. **Rank-$N$ Kasteleyn theorem on surfaces (Theorem 3)**:
   defines `spinBlowupMultiwebTrace` (`tr_η(m, Φ)`) and proves
   `det(K_η(Φ)) = (refSignN bIdx wIdx R N ε) * ∑ m : Multiweb Γ N, tr_η(m, Φ)` over any
   commutative ring `S`, together with its gauge-fixed (`signingOfSpin`) and racetrack-crossing
   formulations.
4. **Planar reduction and homology-class partition functions (Corollary 4)**: proves genus-zero
   reduction (`det_twistedKasteleynMatrix_of_genus_zero`, `_field`) directly to `multiwebTrace`
   from `MultiwebSplit`, defines `homologyBlowupMultiwebTrace` (`tr_ξ`), `homologyPartitionFunc`
   (`Z_ξ`), and `totalPartitionFunc` (`Z`), and proves both spin-inversion and Arf-sum formulas of
   Corollary 4 over any commutative ring `S` with `[Invertible (2 : S)]`.

The blowup Grassmann calculus (`lem:grassmann_equals_winding_blowup`,
Eq. `\ref{eq:higher_rank_grassmann_sign_claim}`, and
`berezinIntegral_twistedKasteleyn_nilpotentExp_eq_det`) is formalized in
`Papers.arxiv_2408_12066.BlowupGrassmann`, and explicit `SL_2(ℚ)` verifications on
`torusDessin` (`g = 1`) and `cycleRibbonGraph 2` (`g = 0`) appear in
`Papers.arxiv_2408_12066.RankNExamples`.

## Main declarations

- `Papers.arxiv_2408_12066.twistedKasteleynMatrix`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_rankOne`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_gauge`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_gaugeConnection`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_eq_sum_blowupMatching`
- `Papers.arxiv_2408_12066.refSignN`,
  `Papers.arxiv_2408_12066.spinBlowupMultiwebTrace`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_eq_spin_sum`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_eq_spin_sum_racetrack`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_signingOfSpin_eq_spin_sum`
- `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_of_genus_zero`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_of_genus_zero_field`
- `Papers.arxiv_2408_12066.homologyBlowupMultiwebTrace`,
  `Papers.arxiv_2408_12066.homologyPartitionFunc`,
  `Papers.arxiv_2408_12066.totalPartitionFunc`,
  `Papers.arxiv_2408_12066.homologyPartitionFunc_eq_spin_sum`,
  `Papers.arxiv_2408_12066.totalPartitionFunc_eq_arf_sum`,
  `Papers.arxiv_2408_12066.sum_multiwebTrace_eq_arf_sum`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section IV
  (lines 655–735 and 793–824, Theorem `\ref{thm:dks_on_surfaces}`, Corollary 4).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv PaperLib PaperLib.SpinStructure TauCeti
open scoped BigOperators Matrix

universe u

section Helpers

private lemma zmod2_eq_zero_or_one_rkN (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma units_int_cast_mul_rkN (R : Type*) [CommRing R] (u v : ℤˣ) :
    ((u * v : ℤˣ) : R) = (u : R) * (v : R) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp

private lemma units_int_cast_sq_rkN (R : Type*) [CommRing R] (u : ℤˣ) :
    (u : R) * (u : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_int_cast_prod_rkN {ι : Type*} (R : Type*) [CommRing R]
    (s : Finset ι) (f : ι → ℤˣ) :
    ((∏ i ∈ s, f i : ℤˣ) : R) = ∏ i ∈ s, (f i : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, units_int_cast_mul_rkN, ih]

private lemma units_int_cast_pow_rkN (R : Type*) [CommRing R] (u : ℤˣ) (N : ℕ) :
    ((u ^ N : ℤˣ) : R) = (u : R) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, pow_succ, units_int_cast_mul_rkN, ih]

end Helpers

/-! ### 1. Twisted Kasteleyn Matrix, Gauge Covariance, and Leibniz Blowup Expansion -/

section TwistedKasteleynMatrix

/-- **Twisted Kasteleyn matrix** `K_η(Φ)` of size `(nN) × (nN)` on `(Fin n × Fin N)` associated to
a Kasteleyn signing `ε`, vertex enumerations `bIdx : Fin n ≃ Γ.B` and `wIdx : Fin n ≃ Γ.W`, and a
rank-`N` graph connection `Φ`, summing `(ε.sign e : S) * Φ e a b` over all edges `e` connecting
`bIdx i` to `wIdx j`. -/
noncomputable def twistedKasteleynMatrix (S : Type*) [CommRing S] {Γ : BipartiteRibbonGraph.{u}}
    {N : ℕ} (ε : KasteleynSigning Γ) {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (Φ : GraphConnection Γ N S) : Matrix (Fin n × Fin N) (Fin n × Fin N) S :=
  Matrix.of fun p q ↦
    ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
      bIdx.symm (Γ.blackEnd e) = p.1 ∧ wIdx.symm (Γ.whiteEnd e) = q.1),
      (ε.sign e : S) * Φ e p.2 q.2

/-- Definitional unfolding of `twistedKasteleynMatrix`. -/
theorem twistedKasteleynMatrix_def (S : Type*) [CommRing S] {Γ : BipartiteRibbonGraph.{u}}
    {N : ℕ} (ε : KasteleynSigning Γ) {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (Φ : GraphConnection Γ N S) :
    twistedKasteleynMatrix S ε bIdx wIdx Φ = Matrix.of fun p q ↦
      ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
        bIdx.symm (Γ.blackEnd e) = p.1 ∧ wIdx.symm (Γ.whiteEnd e) = q.1),
        (ε.sign e : S) * Φ e p.2 q.2 := by
  rfl

/-- Entrywise evaluation of `twistedKasteleynMatrix`. -/
@[simp]
theorem twistedKasteleynMatrix_apply (S : Type*) [CommRing S] {Γ : BipartiteRibbonGraph.{u}}
    {N : ℕ} (ε : KasteleynSigning Γ) {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (Φ : GraphConnection Γ N S) (p q : Fin n × Fin N) :
    twistedKasteleynMatrix S ε bIdx wIdx Φ p q =
      ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
        bIdx.symm (Γ.blackEnd e) = p.1 ∧ wIdx.symm (Γ.whiteEnd e) = q.1),
        (ε.sign e : S) * Φ e p.2 q.2 := by
  rfl

/-- Entrywise evaluation of `twistedKasteleynMatrix` filtered directly by `Γ.blackEnd e = bIdx p.1`
and `Γ.whiteEnd e = wIdx q.1`. -/
theorem twistedKasteleynMatrix_apply_eq_sum_filter (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (ε : KasteleynSigning Γ) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (Φ : GraphConnection Γ N S)
    [DecidableEq Γ.B] [DecidableEq Γ.W] (p q : Fin n × Fin N) :
    twistedKasteleynMatrix S ε bIdx wIdx Φ p q =
      ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
        Γ.blackEnd e = bIdx p.1 ∧ Γ.whiteEnd e = wIdx q.1),
        (ε.sign e : S) * Φ e p.2 q.2 := by
  rw [twistedKasteleynMatrix_apply]
  congr 1; ext e
  simp [bIdx.symm_apply_eq, wIdx.symm_apply_eq]

/-- At rank `N = 1` with the trivial unit connection `1`, `det(twistedKasteleynMatrix)` reduces
identically to `det(kasteleynMatrix)`. -/
theorem det_twistedKasteleynMatrix_rankOne (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) :
    (twistedKasteleynMatrix S ε bIdx wIdx (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) S))).det =
      (kasteleynMatrix S ε bIdx wIdx).det := by
  let eqv : Fin n ≃ Fin n × Fin 1 :=
    ⟨fun i ↦ (i, 0), Prod.fst, fun _ ↦ rfl, fun ⟨i, a⟩ ↦ by fin_cases a; rfl⟩
  rw [← Matrix.det_submatrix_equiv_self eqv]
  congr 1; ext i j
  simp [eqv]

/-- Determinant scaling of `twistedKasteleynMatrix` under a vertex sign gauge `(gB, gW)` of the
Kasteleyn signing `ε`. -/
theorem det_twistedKasteleynMatrix_gauge (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ)
    (ε : KasteleynSigning Γ) {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S (gaugeKasteleynSigning gB gW ε) bIdx wIdx Φ).det =
      ((∏ b : Γ.B, (gB b : S)) * (∏ w : Γ.W, (gW w : S))) ^ N *
        (twistedKasteleynMatrix S ε bIdx wIdx Φ).det := by
  have hmat : twistedKasteleynMatrix S (gaugeKasteleynSigning gB gW ε) bIdx wIdx Φ =
      Matrix.diagonal (fun p : Fin n × Fin N ↦ (gB (bIdx p.1) : S)) *
        twistedKasteleynMatrix S ε bIdx wIdx Φ *
        Matrix.diagonal (fun q : Fin n × Fin N ↦ (gW (wIdx q.1) : S)) := by
    ext p q
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
      twistedKasteleynMatrix_apply, twistedKasteleynMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨hb, hw⟩ := (Finset.mem_filter.mp he).2
    have hb' : Γ.blackEnd e = bIdx p.1 := bIdx.symm_apply_eq.mp hb
    have hw' : Γ.whiteEnd e = wIdx q.1 := wIdx.symm_apply_eq.mp hw
    rw [gaugeKasteleynSigning_sign, hb', hw', units_int_cast_mul_rkN, units_int_cast_mul_rkN]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [bIdx.prod_comp (fun b ↦ (gB b : S) ^ N), wIdx.prod_comp (fun w ↦ (gW w : S) ^ N),
    Finset.prod_pow, Finset.prod_pow, mul_pow]
  ring

/-- Determinant covariance of `twistedKasteleynMatrix` under a rank-`N` vertex gauge
transformation `gaugeConnection hB hW Φ`. -/
theorem det_twistedKasteleynMatrix_gaugeConnection (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (ε : KasteleynSigning Γ) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (hB : Γ.B → Matrix (Fin N) (Fin N) S) (hW : Γ.W → Matrix (Fin N) (Fin N) S)
    (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S ε bIdx wIdx (gaugeConnection hB hW Φ)).det =
      (∏ b : Γ.B, (hB b).det) * (∏ w : Γ.W, (hW w).det) *
        (twistedKasteleynMatrix S ε bIdx wIdx Φ).det := by
  let swap : Fin n × Fin N ≃ Fin N × Fin n := Equiv.prodComm (Fin n) (Fin N)
  let DB : Matrix (Fin n × Fin N) (Fin n × Fin N) S :=
    (Matrix.blockDiagonal (fun i : Fin n ↦ hB (bIdx i))).submatrix swap swap
  let DW : Matrix (Fin n × Fin N) (Fin n × Fin N) S :=
    (Matrix.blockDiagonal (fun j : Fin n ↦ hW (wIdx j))).submatrix swap swap
  have hmat : twistedKasteleynMatrix S ε bIdx wIdx (gaugeConnection hB hW Φ) =
      DB * twistedKasteleynMatrix S ε bIdx wIdx Φ * DW := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply]
    have hDBK : ∀ l : Fin n × Fin N,
        (DB * twistedKasteleynMatrix S ε bIdx wIdx Φ) (i, a) l =
          ∑ x : Fin N, hB (bIdx i) a x *
            twistedKasteleynMatrix S ε bIdx wIdx Φ (i, x) l := fun l ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun x _ ↦ by
        simp [DB, swap, Matrix.blockDiagonal_apply, hki.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [DB, swap, Matrix.blockDiagonal_apply]
    simp_rw [hDBK, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ Finset.sum_eq_zero fun y _ ↦ by
      simp [DW, swap, Matrix.blockDiagonal_apply, hlj])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    have hDW : ∀ y : Fin N, DW (j, y) (j, b) = hW (wIdx j) y b := fun y ↦ by
      simp [DW, swap, Matrix.blockDiagonal_apply]
    simp_rw [hDW, twistedKasteleynMatrix_apply, gaugeConnection_def]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hswap1 : ∀ y : Fin N,
        (∑ x : Fin N, ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
            bIdx.symm (Γ.blackEnd e) = i ∧ wIdx.symm (Γ.whiteEnd e) = j),
          hB (bIdx i) a x * ((ε.sign e : S) * Φ e x y) * hW (wIdx j) y b) =
        ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
            bIdx.symm (Γ.blackEnd e) = i ∧ wIdx.symm (Γ.whiteEnd e) = j),
          ∑ x : Fin N,
            hB (bIdx i) a x * ((ε.sign e : S) * Φ e x y) * hW (wIdx j) y b :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨hb, hw⟩ := (Finset.mem_filter.mp he).2
    rw [bIdx.symm_apply_eq.mp hb, wIdx.symm_apply_eq.mp hw]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_submatrix_equiv_self swap, Matrix.det_blockDiagonal,
    Matrix.det_submatrix_equiv_self swap, Matrix.det_blockDiagonal,
    bIdx.prod_comp (fun b ↦ (hB b).det), wIdx.prod_comp (fun w ↦ (hW w).det)]
  ring

private noncomputable def blowupMatchingOfChoice {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (σ : Equiv.Perm (Fin n × Fin N))
    (f : Fin n × Fin N → Γ.E)
    (hfB : ∀ p, bIdx.symm (Γ.blackEnd (f p)) = p.1)
    (hfW : ∀ p, wIdx.symm (Γ.whiteEnd (f p)) = (σ p).1) : BlowupMatching Γ N where
  edges := Finset.univ.image fun p : Fin n × Fin N ↦ (f p, p.2, (σ p).2)
  existsUnique_black b i := by
    let p : Fin n × Fin N := (bIdx.symm b, i)
    refine ⟨(f p, p.2, (σ p).2),
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p), bIdx.symm.injective (hfB p), rfl⟩, ?_⟩
    rintro x ⟨hx, hbx, hix⟩
    obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hx
    have hp'1 : p'.1 = bIdx.symm b := by rw [← hfB p', hbx]
    have hp' : p' = p := Prod.ext hp'1 hix
    subst hp'; rfl
  existsUnique_white w j := by
    let p : Fin n × Fin N := σ⁻¹ (wIdx.symm w, j)
    have hsp : σ p = (wIdx.symm w, j) := σ.apply_symm_apply (wIdx.symm w, j)
    refine ⟨(f p, p.2, (σ p).2),
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p),
        wIdx.symm.injective ((hfW p).trans (congrArg Prod.fst hsp)),
        congrArg Prod.snd hsp⟩, ?_⟩
    rintro x ⟨hx, hwx, hjx⟩
    obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hx
    have hsp' : σ p' = (wIdx.symm w, j) :=
      Prod.ext ((hfW p').symm.trans (congrArg wIdx.symm hwx)) hjx
    have hp' : p' = p := σ.injective (hsp'.trans hsp.symm)
    subst hp'; rfl

/-- **Leibniz blowup-matching expansion** of the twisted Kasteleyn determinant over any
commutative ring `S`, including multigraphs with parallel edges (`main.tex:794–812`). -/
theorem det_twistedKasteleynMatrix_eq_sum_blowupMatching (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ) {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S ε bIdx wIdx Φ).det =
      ∑ M : BlowupMatching Γ N,
        ((M.matchingPerm bIdx wIdx).sign : S) *
          (∏ x ∈ M.edges, (ε.sign x.1 : S)) * M.connectionWeight Φ := by
  classical
  let E_pq (p q : Fin n × Fin N) : Finset Γ.E :=
    Finset.univ.filter fun e : Γ.E ↦
      bIdx.symm (Γ.blackEnd e) = p.1 ∧ wIdx.symm (Γ.whiteEnd e) = q.1
  rw [← Matrix.det_transpose (twistedKasteleynMatrix S ε bIdx wIdx Φ), Matrix.det_apply]
  have htrans : (∑ σ : Equiv.Perm (Fin n × Fin N),
      σ.sign • ∏ p : Fin n × Fin N, (twistedKasteleynMatrix S ε bIdx wIdx Φ)ᵀ (σ p) p) =
      ∑ σ : Equiv.Perm (Fin n × Fin N), ∑ f : (p : Fin n × Fin N) → E_pq p (σ p),
        (σ.sign : S) *
          (∏ p : Fin n × Fin N, (ε.sign (f p).1 : S)) *
          (∏ p : Fin n × Fin N, Φ (f p).1 p.2 (σ p).2) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : (∏ p : Fin n × Fin N, (twistedKasteleynMatrix S ε bIdx wIdx Φ)ᵀ (σ p) p) =
        ∑ f : (p : Fin n × Fin N) → E_pq p (σ p),
          (∏ p : Fin n × Fin N, (ε.sign (f p).1 : S)) *
            (∏ p : Fin n × Fin N, Φ (f p).1 p.2 (σ p).2) := by
      simp only [Matrix.transpose_apply, twistedKasteleynMatrix_apply]
      change (∏ p : Fin n × Fin N, ∑ e ∈ E_pq p (σ p), (ε.sign e : S) * Φ e p.2 (σ p).2) = _
      rw [Finset.prod_univ_sum (fun p ↦ E_pq p (σ p))
          (fun p e ↦ (ε.sign e : S) * Φ e p.2 (σ p).2), ← Finset.sum_coe_sort]
      refine Fintype.sum_equiv
        { toFun := fun f p ↦ ⟨f.1 p, (Fintype.mem_piFinset.mp f.2) p⟩
          invFun := fun f ↦ ⟨fun p ↦ (f p).1, Fintype.mem_piFinset.mpr fun p ↦ (f p).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun f ↦ ?_
      rw [Finset.prod_mul_distrib]; rfl
    rw [hprod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp [Units.smul_def, mul_assoc]
  rw [htrans, ← Fintype.sum_sigma']
  refine Finset.sum_bij (fun q _ ↦
      blowupMatchingOfChoice bIdx wIdx q.1 (fun p ↦ (q.2 p).1)
        (fun p ↦ (Finset.mem_filter.mp (q.2 p).2).2.1)
        (fun p ↦ (Finset.mem_filter.mp (q.2 p).2).2.2))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨σ₁, f₁⟩ _ ⟨σ₂, f₂⟩ _ heq
    have hE : (Finset.univ.image fun p : Fin n × Fin N ↦ ((f₁ p).1, p.2, (σ₁ p).2)) =
        Finset.univ.image fun p : Fin n × Fin N ↦ ((f₂ p).1, p.2, (σ₂ p).2) :=
      congrArg BlowupMatching.edges heq
    have hM : ∀ p : Fin n × Fin N,
        ((f₁ p).1, p.2, (σ₁ p).2) = ((f₂ p).1, p.2, (σ₂ p).2) := fun p ↦ by
      obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp
        (hE ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p))
      have hfe : (f₂ p').1 = (f₁ p).1 := congrArg Prod.fst hp'
      have hp1 : p'.1 = p.1 :=
        (Finset.mem_filter.mp (f₂ p').2).2.1.symm.trans
          ((congrArg (fun x ↦ bIdx.symm (Γ.blackEnd x)) hfe).trans
            (Finset.mem_filter.mp (f₁ p).2).2.1)
      have hp2 : p'.2 = p.2 := congrArg (fun z : BlowupEdge Γ N ↦ z.2.1) hp'
      have hpeq : p' = p := Prod.ext hp1 hp2
      exact hp'.symm.trans (by rw [hpeq])
    have hf_eq : ∀ p, (f₁ p).1 = (f₂ p).1 := fun p ↦ congrArg Prod.fst (hM p)
    have hσ : σ₁ = σ₂ := Equiv.ext fun p ↦ Prod.ext
      ((Finset.mem_filter.mp (f₁ p).2).2.2.symm.trans
        (by rw [hf_eq p]; exact (Finset.mem_filter.mp (f₂ p).2).2.2))
      (congrArg (fun z : BlowupEdge Γ N ↦ z.2.2) (hM p))
    subst hσ; exact Sigma.ext rfl (heq_of_eq (funext fun p ↦ Subtype.ext (hf_eq p)))
  · intro M _
    refine ⟨⟨M.matchingPerm bIdx wIdx, fun p ↦ ⟨(M.blackEdge (bIdx p.1) p.2).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩⟩, Finset.mem_univ _, ?_⟩
    · rw [M.blackEnd_blackEdge, bIdx.symm_apply_apply]
    · rw [BlowupMatching.matchingPerm_apply, BlowupMatching.toEquiv_apply]
    · ext ⟨e, i, j⟩
      simp only [blowupMatchingOfChoice, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hmem := M.blackEdge_mem (bIdx p.1) p.2
        have hp1 : (M.blackEdge (bIdx p.1) p.2).1 = e := congrArg Prod.fst hp
        have hbe : M.blackEdge (bIdx p.1) p.2 = (e, i, j) := by
          refine Prod.ext hp1 (Prod.ext ?_ ?_)
          · rw [M.fst_blackEdge]
            exact congrArg (fun z : BlowupEdge Γ N ↦ z.2.1) hp
          · have h2 : (M.blackEdge (bIdx p.1) p.2).2.2 = (M.matchingPerm bIdx wIdx p).2 := by
              rw [BlowupMatching.matchingPerm_apply, BlowupMatching.toEquiv_apply]
            rw [h2]
            exact congrArg (fun z : BlowupEdge Γ N ↦ z.2.2) hp
        exact hbe ▸ hmem
      · refine ⟨(bIdx.symm (Γ.blackEnd e), i), ?_⟩
        have hbe : M.blackEdge (bIdx (bIdx.symm (Γ.blackEnd e))) i = (e, i, j) := by
          rw [bIdx.apply_symm_apply]; exact (M.eq_blackEdge_of_mem hx rfl rfl).symm
        dsimp only; rw [BlowupMatching.matchingPerm_apply, BlowupMatching.toEquiv_apply, hbe]
  · rintro ⟨σ, f⟩ _
    dsimp only
    let g : Fin n × Fin N → BlowupEdge Γ N := fun p ↦ ((f p).1, p.2, (σ p).2)
    let M := blowupMatchingOfChoice bIdx wIdx σ (fun p ↦ (f p).1)
      (fun p ↦ (Finset.mem_filter.mp (f p).2).2.1)
      (fun p ↦ (Finset.mem_filter.mp (f p).2).2.2)
    have hperm : M.matchingPerm bIdx wIdx = σ := Equiv.ext fun p ↦ by
      have hbe : Γ.blackEnd (f p).1 = bIdx p.1 := bIdx.symm.injective
        ((Finset.mem_filter.mp (f p).2).2.1.trans (bIdx.symm_apply_apply p.1).symm)
      have hwe : M.blackEdge (bIdx p.1) p.2 = g p :=
        (M.eq_blackEdge_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hbe rfl).symm
      rw [BlowupMatching.matchingPerm_apply, BlowupMatching.toEquiv_apply, hwe]
      exact Prod.ext (Finset.mem_filter.mp (f p).2).2.2 rfl
    have hinj : Function.Injective g := fun p₁ p₂ h ↦ by
      have hfe : (f p₁).1 = (f p₂).1 := congrArg Prod.fst h
      have h1 : p₁.1 = p₂.1 :=
        (Finset.mem_filter.mp (f p₁).2).2.1.symm.trans
          ((congrArg (fun x ↦ bIdx.symm (Γ.blackEnd x)) hfe).trans
            (Finset.mem_filter.mp (f p₂).2).2.1)
      exact Prod.ext h1 (congrArg (fun z : BlowupEdge Γ N ↦ z.2.1) h)
    rw [hperm, M.connectionWeight_def]
    change _ = (σ.sign : S) * (∏ x ∈ Finset.univ.image g, (ε.sign x.1 : S)) *
      ∏ x ∈ Finset.univ.image g, Φ x.1 x.2.1 x.2.2
    rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h),
      Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]

end TwistedKasteleynMatrix

/-! ### 2. Rank-$N$ Reference Sign -/

section RefSignN

/-- Reference sign factor `((R.matchingPerm bIdx wIdx).sign * ∏ e ∈ R.edges, ε.sign e) ^ N ∈ ℤˣ`
for rank-`N` dimer models (`main.tex:659`, `827–833`, `836`). -/
noncomputable def refSignN {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ) (N : ℕ)
    (ε : KasteleynSigning Γ) : ℤˣ :=
  ((R.matchingPerm bIdx wIdx).sign * ∏ e ∈ R.edges, ε.sign e) ^ N

/-- Definitional unfolding of `refSignN`. -/
theorem refSignN_def {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ) (N : ℕ)
    (ε : KasteleynSigning Γ) :
    refSignN bIdx wIdx R N ε =
      ((R.matchingPerm bIdx wIdx).sign * ∏ e ∈ R.edges, ε.sign e) ^ N := by
  rfl

/-- At `N = 1`, `refSignN` reduces identically to `refSign₁`. -/
@[simp]
theorem refSignN_one {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (ε : KasteleynSigning Γ) :
    refSignN bIdx wIdx R 1 ε = refSign₁ bIdx wIdx R ε := by
  simp [refSignN_def, refSign₁_def]

/-- When `ε` equals `+1` on all edges of `R`, `refSignN` depends only on `R.matchingPerm` and
`N`. -/
theorem refSignN_eq_of_sign_eq_one {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ) (N : ℕ)
    (ε : KasteleynSigning Γ) (hR : ∀ e ∈ R.edges, ε.sign e = 1) :
    refSignN bIdx wIdx R N ε = (R.matchingPerm bIdx wIdx).sign ^ N := by
  rw [refSignN_def, Finset.prod_eq_one hR, mul_one]

/-- Covariance of `refSignN` under vertex sign gauge transformations `(gB, gW)`. -/
theorem refSignN_gauge {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ) (N : ℕ)
    (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ) (ε : KasteleynSigning Γ) :
    refSignN bIdx wIdx R N (gaugeKasteleynSigning gB gW ε) =
      ((∏ b : Γ.B, gB b) * (∏ w : Γ.W, gW w)) ^ N * refSignN bIdx wIdx R N ε := by
  have h1 := refSign₁_gauge bIdx wIdx R gB gW ε
  simp only [refSign₁_def] at h1
  rw [refSignN_def, refSignN_def, h1, mul_pow]

end RefSignN

/-! ### 3. Rank-$N$ Kasteleyn Theorem on Surfaces (Theorem 3) -/

section RankNTheorem

/-- **Spin-twisted multiweb blowup trace** `tr_η(m, Φ)` (`\label{thm:dks_on_surfaces}`,
`main.tex:665–686`), weighting each blowup matching `M` above `m` by
`M.blowupSign R.ciliation * (-1)^η([M ⊔ ℛ̃]) * M.connectionWeight Φ`. -/
noncomputable def spinBlowupMultiwebTrace (S : Type*) [CommRing S] {Γ : BipartiteRibbonGraph.{u}}
    {N : ℕ} (R : DimerCover Γ) (η : QuadraticRefinement (surfaceIntersectionForm Γ))
    (m : Multiweb Γ N) (Φ : GraphConnection Γ N S) : S :=
  ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦ M.toMultiweb = m),
    ((M.blowupSign R.ciliation : S) *
      (-1 : S) ^ (η (toSurfaceHomology Γ (blowupDiffCycle M R))).val) *
      M.connectionWeight Φ

/-- Definitional unfolding of `spinBlowupMultiwebTrace`. -/
theorem spinBlowupMultiwebTrace_def (S : Type*) [CommRing S] {Γ : BipartiteRibbonGraph.{u}}
    {N : ℕ} (R : DimerCover Γ) (η : QuadraticRefinement (surfaceIntersectionForm Γ))
    (m : Multiweb Γ N) (Φ : GraphConnection Γ N S) :
    spinBlowupMultiwebTrace S R η m Φ =
      ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦ M.toMultiweb = m),
        ((M.blowupSign R.ciliation : S) *
          (-1 : S) ^ (η (toSurfaceHomology Γ (blowupDiffCycle M R))).val) *
          M.connectionWeight Φ := by
  rfl

/-- Racetrack-crossing expression for `spinBlowupMultiwebTrace`, replacing `M.blowupSign
R.ciliation` with `(-1 : S) ^ racetrackTotalCrossings M R`. -/
theorem spinBlowupMultiwebTrace_eq_racetrack (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) (m : Multiweb Γ N)
    (Φ : GraphConnection Γ N S) :
    spinBlowupMultiwebTrace S R η m Φ =
      ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦ M.toMultiweb = m),
        ((-1 : S) ^ racetrackTotalCrossings M R *
          (-1 : S) ^ (η (toSurfaceHomology Γ (blowupDiffCycle M R))).val) *
          M.connectionWeight Φ := by
  rw [spinBlowupMultiwebTrace_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hrt : (M.blowupSign R.ciliation : S) = (-1 : S) ^ racetrackTotalCrossings M R := by
    have hz := congrArg (Int.castRingHom S) (neg_one_pow_racetrackTotalCrossings M R)
    simpa using hz.symm
  rw [hrt]

/-- **Rank-$N$ Kasteleyn theorem on surfaces** (Theorem 3,
`main.tex:657–687`): over any commutative ring `S`, `det(K_η(Φ))` equals `refSignN` times the
sum over all multiwebs `m : Multiweb Γ N` of `spinBlowupMultiwebTrace S R (kasteleynQuadRefinement
R ε) m Φ`. -/
theorem det_twistedKasteleynMatrix_eq_spin_sum (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S ε bIdx wIdx Φ).det =
      (refSignN bIdx wIdx R N ε : S) *
        ∑ m : Multiweb Γ N,
          spinBlowupMultiwebTrace S R (kasteleynQuadRefinement R ε) m Φ := by
  classical
  rw [det_twistedKasteleynMatrix_eq_sum_blowupMatching S ε bIdx wIdx Φ]
  have hterm : ∀ M : BlowupMatching Γ N,
      ((M.matchingPerm bIdx wIdx).sign : S) *
          (∏ x ∈ M.edges, (ε.sign x.1 : S)) * M.connectionWeight Φ =
        (refSignN bIdx wIdx R N ε : S) *
          (((M.blowupSign R.ciliation : S) *
            (-1 : S) ^
              (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val) *
            M.connectionWeight Φ) := fun M ↦ by
    have hfac := congrArg (Units.coeHom ℤ) (kasteleyn_blowupMatching_sign_eq bIdx wIdx M R ε)
    have hS := congrArg (Int.castRingHom S) hfac
    simp only [Units.coeHom_apply, map_mul, map_pow, Int.coe_castRingHom] at hS
    have hprodM : (∏ x ∈ M.edges, (ε.sign x.1 : S)) =
        ((∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : S) := (units_int_cast_prod_rkN S M.edges _).symm
    have hprodR : (∏ e ∈ R.edges, (ε.sign e : S)) =
        ((∏ e ∈ R.edges, ε.sign e : ℤˣ) : S) := (units_int_cast_prod_rkN S R.edges _).symm
    rw [hprodM]
    change (((M.matchingPerm bIdx wIdx).sign : S) * ((∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : S)) *
        M.connectionWeight Φ = _
    rw [← units_int_cast_mul_rkN]
    have hcast : (((M.matchingPerm bIdx wIdx).sign * ∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : S) =
        (refSignN bIdx wIdx R N ε : S) * (M.blowupSign R.ciliation : S) *
          (-1 : S) ^
            (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
      rw [refSignN_def, units_int_cast_pow_rkN, units_int_cast_mul_rkN,
        units_int_cast_prod_rkN, M.blowupSign_def]
      simpa [← hprodR, mul_assoc] using hS
    rw [hcast]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (BlowupMatching Γ N))
    BlowupMatching.toMultiweb
    (fun M ↦ ((M.blowupSign R.ciliation : S) *
      (-1 : S) ^
        (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val) *
      M.connectionWeight Φ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [spinBlowupMultiwebTrace_def]

/-- Racetrack-crossing formulation of `det_twistedKasteleynMatrix_eq_spin_sum`. -/
theorem det_twistedKasteleynMatrix_eq_spin_sum_racetrack (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S ε bIdx wIdx Φ).det =
      (refSignN bIdx wIdx R N ε : S) *
        ∑ m : Multiweb Γ N,
          ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦ M.toMultiweb = m),
            ((-1 : S) ^ racetrackTotalCrossings M R *
              (-1 : S) ^
                (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val) *
              M.connectionWeight Φ := by
  rw [det_twistedKasteleynMatrix_eq_spin_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ spinBlowupMultiwebTrace_eq_racetrack S R _ m Φ

/-- Gauge-fixed specialization of `det_twistedKasteleynMatrix_eq_spin_sum` for `signingOfSpin R η`,
making the leading reference sign `(R.matchingPerm bIdx wIdx).sign ^ N` independent of `η`. -/
theorem det_twistedKasteleynMatrix_signingOfSpin_eq_spin_sum (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (η : QuadraticRefinement (surfaceIntersectionForm Γ))
    (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S (signingOfSpin R η) bIdx wIdx Φ).det =
      (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) *
        ∑ m : Multiweb Γ N, spinBlowupMultiwebTrace S R η m Φ := by
  rw [det_twistedKasteleynMatrix_eq_spin_sum S bIdx wIdx R (signingOfSpin R η) Φ,
    refSignN_eq_of_sign_eq_one bIdx wIdx R N (signingOfSpin R η)
      (fun _ he ↦ signingOfSpin_sign_of_mem R η he),
    kasteleynQuadRefinement_signingOfSpin]

end RankNTheorem

/-! ### 4. Planar Reduction and Homology-Class Partition Functions (Corollary 4) -/

section PlanarAndPartitionFunctions

/-- On a connected genus-zero bipartite ribbon graph `Γ`, `SurfaceHomologyZ2 Γ` is trivial, so
`spinBlowupMultiwebTrace S R η m Φ` coincides identically with `blowupMultiwebTrace m R.ciliation
Φ` (`main.tex:688`). -/
theorem spinBlowupMultiwebTrace_of_genus_zero (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) (hgenus : Γ.genus = 0)
    {N : ℕ} (R : DimerCover Γ) (η : QuadraticRefinement (surfaceIntersectionForm Γ))
    (m : Multiweb Γ N) (Φ : GraphConnection Γ N S) :
    spinBlowupMultiwebTrace S R η m Φ = blowupMultiwebTrace m R.ciliation Φ := by
  have hfin0 : Module.finrank (ZMod 2) (SurfaceHomologyZ2 Γ) = 0 := by
    rw [finrank_surfaceHomologyZ2 hΓ, hgenus, mul_zero]
  have _ : Subsingleton (SurfaceHomologyZ2 Γ) := Module.finrank_zero_iff.mp hfin0
  rw [spinBlowupMultiwebTrace_def, blowupMultiwebTrace_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hz : toSurfaceHomology Γ (blowupDiffCycle M R) = 0 := Subsingleton.elim _ _
  rw [hz, QuadraticRefinement.map_zero, ZMod.val_zero, pow_zero, mul_one]

/-- **Planar reduction of Theorem 3** (`main.tex:688`): on a connected genus-zero surface graph `Γ`,
`det(K_η(Φ))` equals `refSignN bIdx wIdx R N ε * ∑ m, blowupMultiwebTrace m R.ciliation Φ` over
any commutative ring `S`. -/
theorem det_twistedKasteleynMatrix_of_genus_zero (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) (hgenus : Γ.genus = 0)
    {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S ε bIdx wIdx Φ).det =
      (refSignN bIdx wIdx R N ε : S) *
        ∑ m : Multiweb Γ N, blowupMultiwebTrace m R.ciliation Φ := by
  rw [det_twistedKasteleynMatrix_eq_spin_sum S bIdx wIdx R ε Φ]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦
    spinBlowupMultiwebTrace_of_genus_zero S hΓ hgenus R (kasteleynQuadRefinement R ε) m Φ

/-- **Planar Douglas–Kenyon–Shi web trace theorem** (`main.tex:688`): over any characteristic-zero
field `K` and rank `0 < N`, on a connected genus-zero surface graph `Γ`, `det(K_η(Φ))` reduces
directly to `± ∑ m : Multiweb Γ N, multiwebTrace m hN R.ciliation Φ`. -/
theorem det_twistedKasteleynMatrix_of_genus_zero_field (K : Type*) [Field K] [CharZero K]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) (hgenus : Γ.genus = 0)
    {n N : ℕ} (hN : 0 < N) (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) (Φ : GraphConnection Γ N K) :
    (twistedKasteleynMatrix K ε bIdx wIdx Φ).det =
      (refSignN bIdx wIdx R N ε : K) *
        ∑ m : Multiweb Γ N, multiwebTrace m hN R.ciliation Φ := by
  rw [det_twistedKasteleynMatrix_of_genus_zero K hΓ hgenus bIdx wIdx R ε Φ]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact (multiwebTrace_eq_blowupMultiwebTrace m hN R.ciliation Φ).symm

/-- **Homology-restricted multiweb trace** `tr_ξ(m, Φ)` (`main.tex:693–712`), summing the blowup
matching weights over blowup matchings above `m` with `[M ⊔ ℛ̃] = ξ ∈ H_1(Σ, ZMod 2)`. -/
noncomputable def homologyBlowupMultiwebTrace (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (R : DimerCover Γ)
    (ξ : SurfaceHomologyZ2 Γ) (m : Multiweb Γ N) (Φ : GraphConnection Γ N S) : S :=
  ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦
      M.toMultiweb = m ∧ toSurfaceHomology Γ (blowupDiffCycle M R) = ξ),
    (M.blowupSign R.ciliation : S) * M.connectionWeight Φ

/-- Definitional unfolding of `homologyBlowupMultiwebTrace`. -/
theorem homologyBlowupMultiwebTrace_def (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (R : DimerCover Γ)
    (ξ : SurfaceHomologyZ2 Γ) (m : Multiweb Γ N) (Φ : GraphConnection Γ N S) :
    homologyBlowupMultiwebTrace S R ξ m Φ =
      ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦
          M.toMultiweb = m ∧ toSurfaceHomology Γ (blowupDiffCycle M R) = ξ),
        (M.blowupSign R.ciliation : S) * M.connectionWeight Φ := by
  rfl

/-- Summing `homologyBlowupMultiwebTrace` over all `ξ : SurfaceHomologyZ2 Γ` recovers
`blowupMultiwebTrace`. -/
theorem sum_homologyBlowupMultiwebTrace (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (R : DimerCover Γ)
    (m : Multiweb Γ N) (Φ : GraphConnection Γ N S) :
    ∑ ξ : SurfaceHomologyZ2 Γ, homologyBlowupMultiwebTrace S R ξ m Φ =
      blowupMultiwebTrace m R.ciliation Φ := by
  classical
  rw [blowupMultiwebTrace_def]
  simp_rw [homologyBlowupMultiwebTrace_def]
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun M : BlowupMatching Γ N ↦ M.toMultiweb = m)
    (fun M ↦ toSurfaceHomology Γ (blowupDiffCycle M R))
    (fun M ↦ (M.blowupSign R.ciliation : S) * M.connectionWeight Φ)]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  congr 1; ext M
  simp [Finset.mem_filter]

/-- Decomposition of `spinBlowupMultiwebTrace S R η m Φ` by homology class `ξ`. -/
theorem sum_homologyBlowupMultiwebTrace_spin (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) (m : Multiweb Γ N)
    (Φ : GraphConnection Γ N S) :
    ∑ ξ : SurfaceHomologyZ2 Γ,
        (-1 : S) ^ (η ξ).val * homologyBlowupMultiwebTrace S R ξ m Φ =
      spinBlowupMultiwebTrace S R η m Φ := by
  classical
  rw [spinBlowupMultiwebTrace_def]
  simp_rw [homologyBlowupMultiwebTrace_def, Finset.mul_sum]
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun M : BlowupMatching Γ N ↦ M.toMultiweb = m)
    (fun M ↦ toSurfaceHomology Γ (blowupDiffCycle M R))
    (fun M ↦ ((M.blowupSign R.ciliation : S) *
      (-1 : S) ^ (η (toSurfaceHomology Γ (blowupDiffCycle M R))).val) *
      M.connectionWeight Φ)]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [← Finset.filter_filter]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  rw [(Finset.mem_filter.mp hM).2]; ring

/-- **Homology-class rank-$N$ partition function** `Z_ξ(Φ) := ∑_m tr_ξ(m, Φ)`
(`main.tex:716`). -/
noncomputable def homologyPartitionFunc (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (N : ℕ) (R : DimerCover Γ)
    (ξ : SurfaceHomologyZ2 Γ) (Φ : GraphConnection Γ N S) : S :=
  ∑ m : Multiweb Γ N, homologyBlowupMultiwebTrace S R ξ m Φ

/-- Definitional unfolding of `homologyPartitionFunc`. -/
theorem homologyPartitionFunc_def (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (N : ℕ) (R : DimerCover Γ)
    (ξ : SurfaceHomologyZ2 Γ) (Φ : GraphConnection Γ N S) :
    homologyPartitionFunc S N R ξ Φ =
      ∑ m : Multiweb Γ N, homologyBlowupMultiwebTrace S R ξ m Φ := by
  rfl

/-- **Total rank-$N$ partition function** `Z(Φ) := ∑_m blowupMultiwebTrace m R.ciliation Φ`
(`main.tex:718`). -/
noncomputable def totalPartitionFunc (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (N : ℕ) (R : DimerCover Γ)
    (Φ : GraphConnection Γ N S) : S :=
  ∑ m : Multiweb Γ N, blowupMultiwebTrace m R.ciliation Φ

/-- Definitional unfolding of `totalPartitionFunc`. -/
theorem totalPartitionFunc_def (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (N : ℕ) (R : DimerCover Γ)
    (Φ : GraphConnection Γ N S) :
    totalPartitionFunc S N R Φ = ∑ m : Multiweb Γ N, blowupMultiwebTrace m R.ciliation Φ := by
  rfl

/-- Summing `homologyPartitionFunc` over all `ξ : SurfaceHomologyZ2 Γ` equals
`totalPartitionFunc`. -/
theorem sum_homologyPartitionFunc (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (N : ℕ) (R : DimerCover Γ)
    (Φ : GraphConnection Γ N S) :
    ∑ ξ : SurfaceHomologyZ2 Γ, homologyPartitionFunc S N R ξ Φ =
      totalPartitionFunc S N R Φ := by
  simp only [homologyPartitionFunc_def, totalPartitionFunc_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ sum_homologyBlowupMultiwebTrace S R m Φ

/-- Over any characteristic-zero field `K` and `0 < N`, `totalPartitionFunc` equals the sum of
normalized split-web traces `multiwebTrace m hN R.ciliation Φ`. -/
theorem totalPartitionFunc_eq_sum_multiwebTrace (K : Type*) [Field K] [CharZero K]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (hN : 0 < N) (R : DimerCover Γ)
    (Φ : GraphConnection Γ N K) :
    totalPartitionFunc K N R Φ =
      ∑ m : Multiweb Γ N, multiwebTrace m hN R.ciliation Φ := by
  rw [totalPartitionFunc_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact (multiwebTrace_eq_blowupMultiwebTrace m hN R.ciliation Φ).symm

private lemma det_signingOfSpin_eq_homologyPartitionFunc_sum (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (η : QuadraticRefinement (surfaceIntersectionForm Γ))
    (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S (signingOfSpin R η) bIdx wIdx Φ).det =
      (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) *
        ∑ ξ : SurfaceHomologyZ2 Γ, (-1 : S) ^ (η ξ).val * homologyPartitionFunc S N R ξ Φ := by
  rw [det_twistedKasteleynMatrix_signingOfSpin_eq_spin_sum]
  congr 1
  simp_rw [← sum_homologyBlowupMultiwebTrace_spin S R η _ Φ, homologyPartitionFunc_def,
    Finset.mul_sum]
  exact Finset.sum_comm

private lemma spin_orthogonality_homology_rkN (S : Type*) [CommRing S] [Invertible (2 : S)]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) (ξ₁ ξ₂ : SurfaceHomologyZ2 Γ) :
    ∑ η : QuadraticRefinement (surfaceIntersectionForm Γ),
      (-1 : S) ^ (η ξ₁).val * (-1 : S) ^ (η ξ₂).val =
      if ξ₁ = ξ₂ then (2 : S) ^ (2 * Γ.genus) else 0 := by
  obtain ⟨η₀⟩ := QuadraticRefinement.exists_quadraticRefinement (surfaceIntersectionForm_isAlt Γ)
  let hB_nd := surfaceIntersectionForm_nondegenerate hΓ
  let e := toHomology hB_nd η₀
  let A := spinPairingMatrix S hB_nd η₀
  have h2 : IsUnit (2 : S) := isUnit_of_invertible (2 : S)
  have hA : ∀ η ξ : QuadraticRefinement (surfaceIntersectionForm Γ),
      A η ξ = (-1 : S) ^ (η (e ξ)).val := fun η ξ ↦ spinPairingMatrix_apply S hB_nd η₀ η ξ
  have hleft : A * A⁻¹ = 1 := by
    ext η η'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinv_eq : ∀ ξ, A⁻¹ ξ η' = Ring.inverse ((2 : S) ^ (2 * Γ.genus)) *
        (-1 : S) ^ (η' (e ξ)).val := fun ξ ↦ surfaceSpinPairingMatrix_inv_apply S hΓ h2 η₀ ξ η'
    simp_rw [hinv_eq, hA, mul_left_comm ((-1 : S) ^ (η (e _)).val), ← Finset.mul_sum]
    by_cases h : η = η'
    · subst h; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      have hsq : ∀ ξ, (-1 : S) ^ (η (e ξ)).val * (-1 : S) ^ (η (e ξ)).val = 1 := fun ξ ↦ by
        rcases zmod2_eq_zero_or_one_rkN (η (e ξ)) with hz | hz <;>
          simp [hz, ZMod.val_one, ZMod.val_zero]
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, card_surfaceSpinStructure hΓ,
        nsmul_eq_mul, mul_one]
      rw [show ((2 ^ (2 * Γ.genus) : ℕ) : S) = (2 : S) ^ (2 * Γ.genus) by push_cast; rfl]
      exact Ring.inverse_mul_cancel _ (h2.pow _)
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
      have horth := surfaceSpinPairingMatrix_row_orthogonal S hΓ η₀ h
      simp only [spinPairingMatrix_apply] at horth
      change Ring.inverse ((2 : S) ^ (2 * Γ.genus)) *
        ∑ ξ : QuadraticRefinement (surfaceIntersectionForm Γ),
          (-1 : S) ^ (η (e ξ)).val * (-1 : S) ^ (η' (e ξ)).val = 0
      rw [horth, mul_zero]
  have hdet : IsUnit A.det := isUnit_iff_exists_inv.mpr
    ⟨A⁻¹.det, by rw [← Matrix.det_mul, hleft, Matrix.det_one]⟩
  have hentry := congrArg (fun M : Matrix _ _ S ↦ M (e.symm ξ₁) (e.symm ξ₂))
    (Matrix.nonsing_inv_mul A hdet)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  have hinv_eq : ∀ η, A⁻¹ (e.symm ξ₁) η =
      Ring.inverse ((2 : S) ^ (2 * Γ.genus)) * (-1 : S) ^ (η ξ₁).val := fun η ↦ by
    rw [surfaceSpinPairingMatrix_inv_apply S hΓ h2 η₀ (e.symm ξ₁) η, e.apply_symm_apply]
  have hA_eq : ∀ η, A η (e.symm ξ₂) = (-1 : S) ^ (η ξ₂).val := fun η ↦ by
    rw [hA, e.apply_symm_apply]
  simp_rw [hinv_eq, hA_eq, mul_assoc, ← Finset.mul_sum] at hentry
  have hm := congrArg ((2 : S) ^ (2 * Γ.genus) * ·) hentry
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (h2.pow _), one_mul] at hm
  rw [hm]; simp only [e.symm.injective.eq_iff]; split_ifs <;> simp

/-- **Homology-class rank-$N$ partition function inversion** (Corollary 4, first identity,
`main.tex:723–728`): on any connected surface graph `Γ`, `Z_ξ(Φ)` is recovered by inverting the
spin pairing matrix against the gauge-fixed twisted Kasteleyn determinants `det(K_η(Φ))`. -/
theorem homologyPartitionFunc_eq_spin_sum (S : Type*) [CommRing S] [Invertible (2 : S)]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (ξ : SurfaceHomologyZ2 Γ) (Φ : GraphConnection Γ N S) :
    homologyPartitionFunc S N R ξ Φ =
      (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) * (⅟(2 : S)) ^ (2 * Γ.genus) *
        ∑ η : QuadraticRefinement (surfaceIntersectionForm Γ),
          (-1 : S) ^ (η ξ).val *
            (twistedKasteleynMatrix S (signingOfSpin R η) bIdx wIdx Φ).det := by
  have hmul : ∀ η : QuadraticRefinement (surfaceIntersectionForm Γ),
      (-1 : S) ^ (η ξ).val *
        (twistedKasteleynMatrix S (signingOfSpin R η) bIdx wIdx Φ).det =
      (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) *
        ∑ ξ' : SurfaceHomologyZ2 Γ,
          ((-1 : S) ^ (η ξ).val * (-1 : S) ^ (η ξ').val) *
            homologyPartitionFunc S N R ξ' Φ := fun η ↦ by
    rw [det_signingOfSpin_eq_homologyPartitionFunc_sum S bIdx wIdx R η Φ,
      mul_left_comm ((-1 : S) ^ (η ξ).val) _, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun ξ' _ ↦ by ring
  simp_rw [hmul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, spin_orthogonality_homology_rkN S hΓ ξ, ite_mul, zero_mul,
    Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ ξ) h)]
  have hsign_sq : (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) *
      (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) = 1 := units_int_cast_sq_rkN S _
  have htwo_inv : (⅟(2 : S)) ^ (2 * Γ.genus) * (2 : S) ^ (2 * Γ.genus) = 1 := by
    rw [← mul_pow, invOf_mul_self, one_pow]
  have hring : (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) *
        (⅟(2 : S)) ^ (2 * Γ.genus) *
        ((((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) *
          ((2 : S) ^ (2 * Γ.genus) * homologyPartitionFunc S N R ξ Φ)) =
      ((((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) *
          (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S)) *
        ((⅟(2 : S)) ^ (2 * Γ.genus) * (2 : S) ^ (2 * Γ.genus)) *
        homologyPartitionFunc S N R ξ Φ := by ring
  rw [hring, hsign_sq, htwo_inv, one_mul, one_mul]

/-- **Rank-$N$ Arf partition function formula** (Corollary 4, second identity, `main.tex:729–734`):
on any connected surface graph `Γ`, `Z(Φ)` equals `± (1 / 2^g) ∑_η Arf(η) det(K_η(Φ))` over all
`2^(2g)` spin structures `η` with gauge-fixed Kasteleyn signings `signingOfSpin R η`. -/
theorem totalPartitionFunc_eq_arf_sum (S : Type*) [CommRing S] [Invertible (2 : S)]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (Φ : GraphConnection Γ N S) :
    totalPartitionFunc S N R Φ =
      (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : S) * (⅟(2 : S)) ^ Γ.genus *
        ∑ η : QuadraticRefinement (surfaceIntersectionForm Γ),
          arfInvariant S Γ.genus η *
            (twistedKasteleynMatrix S (signingOfSpin R η) bIdx wIdx Φ).det := by
  rw [← sum_homologyPartitionFunc]
  simp_rw [homologyPartitionFunc_eq_spin_sum S hΓ bIdx wIdx R _ Φ, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  have harf_eq : ∀ η : QuadraticRefinement (surfaceIntersectionForm Γ),
      (∑ ξ : SurfaceHomologyZ2 Γ, (-1 : S) ^ (η ξ).val) =
        (2 : S) ^ Γ.genus * arfInvariant S Γ.genus η := fun η ↦ by
    rw [arfInvariant_def]
    have hgauss : (arfGaussSum η : S) = ∑ ξ : SurfaceHomologyZ2 Γ, (-1 : S) ^ (η ξ).val := by
      rw [arfGaussSum_def, Int.cast_sum]; exact Finset.sum_congr rfl fun ξ _ ↦ by simp
    rw [hgauss, ← mul_assoc, ← mul_pow, mul_invOf_self, one_pow, one_mul]
  simp_rw [harf_eq, mul_assoc]
  rw [← Finset.mul_sum]
  have hpow : (⅟(2 : S)) ^ (2 * Γ.genus) * (2 : S) ^ Γ.genus = (⅟(2 : S)) ^ Γ.genus := by
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, invOf_mul_self, one_pow, mul_one]
  rw [← mul_assoc (⅟(2 : S) ^ _), hpow]

/-- Field-level `multiwebTrace` form of Corollary 4 (`main.tex:175`, `729–734`) over any
characteristic-zero field `K` and `0 < N`. -/
theorem sum_multiwebTrace_eq_arf_sum (K : Type*) [Field K] [CharZero K]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) {n N : ℕ} (hN : 0 < N)
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (Φ : GraphConnection Γ N K) :
    (∑ m : Multiweb Γ N, multiwebTrace m hN R.ciliation Φ) =
      (((R.matchingPerm bIdx wIdx).sign ^ N : ℤˣ) : K) * (2⁻¹ : K) ^ Γ.genus *
        ∑ η : QuadraticRefinement (surfaceIntersectionForm Γ),
          arfInvariant K Γ.genus η *
            (twistedKasteleynMatrix K (signingOfSpin R η) bIdx wIdx Φ).det := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [← totalPartitionFunc_eq_sum_multiwebTrace K hN R Φ,
    totalPartitionFunc_eq_arf_sum K hΓ bIdx wIdx R Φ]
  simp [invOf_eq_inv]

end PlanarAndPartitionFunctions

end Papers.arxiv_2408_12066
end
