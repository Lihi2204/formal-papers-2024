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

public import Papers.arxiv_2408_12066.RankNDimers

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Blowup Grassmann Chain Reduction and Pair Evaluation (Section IV.B)

Formalizes the blowup Grassmann calculus of Section IV.B of Sri
Tata, *Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`):

1. **Consecutive reference-edge chain collapse (`prod_blowupChain_grassmann_kasteleyn`,
   `prod_blowupChain_flanked_grassmann_kasteleyn`)**: specializes
   `ExteriorAlgebra.prod_blowupChain_grassmann` to `κ := (Γ.B × Fin N) ⊕ (Γ.W × Fin N)` to
   extract `(-1) ^ (r - 1)` for `r` consecutive reference-edge visits (`main.tex:874–915`).
2. **Blowup alternating-cycle & doubled-edge sign identities
   (`lem:grassmann_equals_winding_blowup`)**: specializes
   `ExteriorAlgebra.prod_alternatingCycle_grassmann`, checks the `m = 1` doubled-edge case, and
   matches both the scalar coefficient (`alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign`)
   and the full Grassmann alternating-cycle product
   (`prod_alternatingCycle_grassmann_blowup_eq_loopSpinSign`) on
   `BlowupAlternatingCycle Γ R₀ N m` against `PoincareHopf.loopSpinSign (C.relativeWinding ε)`.
3. **Global blowup Grassmann pair evaluation (`eq:higher_rank_grassmann_sign_claim`, Eq. (38))**:
   defines `blowupGrassmannProd` and `refBlowupConjGrassmannProd`, proves the global sign
   factorization `blowupGrassmannProd_eq_refSignN_mul_monomial`, shows reference sign cancellation
   in `blowupPairGrassmann_eq_sign`, evaluates the paired Berezin integral
   (`berezinIntegral_blowupPairGrassmann_eq_sign`), and establishes the exponential Berezin
   representation of `det(twistedKasteleynMatrix)`
   (`berezinIntegral_twistedKasteleyn_nilpotentExp_eq_det`).
4. **Racetrack-loop Grassmann, Berezin, and determinant bridges (`main.tex:920–957`)**: lifts
   `prod_loopSpinSign_racetrack_kasteleyn` to the paired Grassmann product
   (`blowupPairGrassmann_eq_racetrackLoops_sign`), paired Berezin integral
   (`berezinIntegral_blowupPairGrassmann_eq_racetrackLoops_sign`), and twisted Kasteleyn
   determinant (`det_twistedKasteleynMatrix_eq_spin_sum_racetrackLoops`).
5. **Non-vacuity verification on `torusDessin`**: constructs an explicit rank-2
   `BlowupAlternatingCycle` on `BipartiteRibbonGraph.torusDessin` verifying `relativeWinding`,
   `PoincareHopf.loopSpinSign`, and `alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign`
   (`blowupAlternatingCycle_torusDessin_verification`).

## Main declarations

- `Papers.arxiv_2408_12066.prod_blowupChain_grassmann_kasteleyn`,
  `Papers.arxiv_2408_12066.prod_blowupChain_flanked_grassmann_kasteleyn`
- `Papers.arxiv_2408_12066.prod_alternatingCycle_grassmann_blowup`,
  `Papers.arxiv_2408_12066.prod_doubledEdge_grassmann_blowup`,
  `Papers.arxiv_2408_12066.alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign`,
  `Papers.arxiv_2408_12066.prod_alternatingCycle_grassmann_blowup_eq_loopSpinSign`
- `Papers.arxiv_2408_12066.blowupGrassmannProd`,
  `Papers.arxiv_2408_12066.refBlowupConjGrassmannProd`,
  `Papers.arxiv_2408_12066.blowupGrassmannProd_eq_refSignN_mul_monomial`,
  `Papers.arxiv_2408_12066.blowupPairGrassmann_eq_sign`,
  `Papers.arxiv_2408_12066.berezinIntegral_blowupPairGrassmann_eq_sign`,
  `Papers.arxiv_2408_12066.berezinIntegral_twistedKasteleyn_nilpotentExp_eq_det`
- `Papers.arxiv_2408_12066.blowupPairGrassmann_eq_racetrackLoops_sign`,
  `Papers.arxiv_2408_12066.berezinIntegral_blowupPairGrassmann_eq_racetrackLoops_sign`,
  `Papers.arxiv_2408_12066.det_twistedKasteleynMatrix_eq_spin_sum_racetrackLoops`
- `Papers.arxiv_2408_12066.blowupAlternatingCycle_torusDessin_verification`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section IV.B
  (lines 825–960, Lemma `\ref{lem:grassmann_equals_winding_blowup}`,
  Eq. `\ref{eq:higher_rank_grassmann_sign_claim}`).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv PaperLib TauCeti
open scoped BigOperators

universe u

section Helpers

private lemma units_int_cast_mul_bg (R : Type*) [CommRing R] (u v : ℤˣ) :
    ((u * v : ℤˣ) : R) = (u : R) * (v : R) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp

private lemma units_int_cast_sq_bg (R : Type*) [CommRing R] (u : ℤˣ) :
    (u : R) * (u : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_int_cast_prod_bg {ι : Type*} (R : Type*) [CommRing R]
    (s : Finset ι) (f : ι → ℤˣ) :
    ((∏ i ∈ s, f i : ℤˣ) : R) = ∏ i ∈ s, (f i : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, units_int_cast_mul_bg, ih]

private lemma units_int_cast_pow_bg (R : Type*) [CommRing R] (u : ℤˣ) (N : ℕ) :
    ((u ^ N : ℤˣ) : R) = (u : R) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, pow_succ, units_int_cast_mul_bg, ih]

private lemma prod_blackEdge_eq_prod_edges_bg {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M : Type*} [CommMonoid M] (B : BlowupMatching Γ N) (f : BlowupEdge Γ N → M) :
    (∏ p : Γ.B × Fin N, f (B.blackEdge p.1 p.2)) = ∏ x ∈ B.edges, f x :=
  Finset.prod_bij (fun p _ ↦ B.blackEdge p.1 p.2) (fun p _ ↦ B.blackEdge_mem p.1 p.2)
    (fun p₁ _ p₂ _ h ↦ Prod.ext
      ((B.blackEnd_blackEdge p₁.1 p₁.2).symm.trans
        ((congrArg (fun z : BlowupEdge Γ N ↦ Γ.blackEnd z.1) h).trans
          (B.blackEnd_blackEdge p₂.1 p₂.2)))
      ((B.fst_blackEdge p₁.1 p₁.2).symm.trans
        ((congrArg (fun z : BlowupEdge Γ N ↦ z.2.1) h).trans (B.fst_blackEdge p₂.1 p₂.2))))
    (fun x hx ↦ ⟨(Γ.blackEnd x.1, x.2.1), Finset.mem_univ _,
      (B.eq_blackEdge_of_mem hx rfl rfl).symm⟩)
    fun _ _ ↦ rfl

private lemma list_ofFn_smul_comm_bg {R M : Type*} [CommRing R] [Ring M] [Algebra R M]
    {n : ℕ} (c : Fin n → R) (f : Fin n → M) :
    (List.ofFn fun i : Fin n ↦ c i • f i).prod = (∏ i : Fin n, c i) • (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
      ih (fun i ↦ c i.succ) (fun i ↦ f i.succ), smul_mul_smul_comm]

private lemma list_ofFn_mul_of_comm_bg {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (f g : Fin n → M), (∀ a c, Commute (g a) (f c)) →
      (List.ofFn fun k ↦ f k * g k).prod = (List.ofFn f).prod * (List.ofFn g).prod
  | 0, _, _, _ => by simp
  | n + 1, f, g, hcomm => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, list_ofFn_mul_of_comm_bg n _ _ (fun a c ↦ hcomm a.succ c.succ)]
    have hc : Commute (g 0) (List.ofFn fun k ↦ f k.succ).prod :=
      Commute.list_prod_right _ _ fun x hx ↦
        let ⟨c, hc⟩ := List.mem_ofFn.mp hx; hc ▸ hcomm 0 c.succ
    set FP := (List.ofFn fun k ↦ f k.succ).prod
    rw [mul_assoc (f 0), ← mul_assoc (g 0), hc.eq, mul_assoc FP, ← mul_assoc (f 0)]

end Helpers

/-! ### Blowup Grassmann Chain Reduction and Pair Evaluation -/

section BlowupGrassmann

/-- **Consecutive reference-edge visit chain reduction** (`main.tex:874–915`): for `r ≥ 1`
consecutive reference-edge visits indexed by `wb : Fin r → Γ.B × Fin N` and
`ww : Fin r → Γ.W × Fin N`, collapsing the `r - 1` connecting edges and `r` reference edges
extracts `(-1) ^ (r - 1)` times the paired vertex Grassmann factors and boundary pair. -/
theorem prod_blowupChain_grassmann_kasteleyn
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (ε : KasteleynSigning Γ)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    {r : ℕ} (hr : 1 ≤ r) (wb : Fin r → Γ.B × Fin N) (ww : Fin r → Γ.W × Fin N)
    (eEven : Fin (r - 1) → Γ.E) (eOdd : Fin r → Γ.E) :
    (List.ofFn fun k : Fin (r - 1) ↦
      (-(ε.sign (eEven k) : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb ⟨k.1, by omega⟩)) *
          ExteriorAlgebra.grassmannGen b (Sum.inr (ww ⟨k.1 + 1, by omega⟩)))).prod *
      (List.ofFn fun k : Fin r ↦
        (ε.sign (eOdd k) : R) •
          (ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww k)) *
            ExteriorAlgebra.grassmannGen b (Sum.inl (wb k)))).prod =
      ((-1 : R) ^ (r - 1) * (∏ k : Fin (r - 1), (ε.sign (eEven k) : R)) *
          (∏ k : Fin r, (ε.sign (eOdd k) : R))) •
        ((List.ofFn fun k : Fin (r - 1) ↦
          (ExteriorAlgebra.grassmannGen b (Sum.inl (wb ⟨k.1, by omega⟩)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb ⟨k.1, by omega⟩))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (ww ⟨k.1 + 1, by omega⟩)) *
            ExteriorAlgebra.grassmannConjGen b
              (Sum.inr (ww ⟨k.1 + 1, by omega⟩)))).prod *
          (ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww ⟨0, hr⟩)) *
            ExteriorAlgebra.grassmannGen b (Sum.inl (wb ⟨r - 1, by omega⟩)))) :=
  ExteriorAlgebra.prod_blowupChain_grassmann b hr (fun k ↦ Sum.inl (wb k))
    (fun k ↦ Sum.inr (ww k)) (fun k ↦ (ε.sign (eEven k) : R)) (fun k ↦ (ε.sign (eOdd k) : R))

/-- **Same-reference-edge chain collapse** (`main.tex:893–912`): when all `2r - 1` consecutive
edges lie above a single reference edge `eRef : Γ.E` flanked by `eLeft` and `eRight`, the sign
simplifies to `(-1) ^ (r - 1) * ε(eLeft) * ε(eRef) * ε(eRight)`. -/
theorem prod_blowupChain_flanked_grassmann_kasteleyn
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (ε : KasteleynSigning Γ)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    {r : ℕ} (hr : 1 ≤ r) (bLeft : Γ.B × Fin N) (wRight : Γ.W × Fin N)
    (wb : Fin r → Γ.B × Fin N) (ww : Fin r → Γ.W × Fin N) (eLeft eRef eRight : Γ.E) :
    ((-(ε.sign eLeft : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl bLeft) *
          ExteriorAlgebra.grassmannGen b (Sum.inr (ww ⟨0, hr⟩)))) *
      ((List.ofFn fun k : Fin (r - 1) ↦
        (-(ε.sign eRef : R)) •
          (ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb ⟨k.1, by omega⟩)) *
            ExteriorAlgebra.grassmannGen b (Sum.inr (ww ⟨k.1 + 1, by omega⟩)))).prod *
        (List.ofFn fun k : Fin r ↦
          (ε.sign eRef : R) •
            (ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww k)) *
              ExteriorAlgebra.grassmannGen b (Sum.inl (wb k)))).prod) *
      ((-(ε.sign eRight : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb ⟨r - 1, by omega⟩)) *
          ExteriorAlgebra.grassmannGen b (Sum.inr wRight))) =
      ((-1 : R) ^ (r - 1) * (ε.sign eLeft : R) * (ε.sign eRef : R) * (ε.sign eRight : R)) •
        ((List.ofFn fun k : Fin (r - 1) ↦
          (ExteriorAlgebra.grassmannGen b (Sum.inl (wb ⟨k.1, by omega⟩)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb ⟨k.1, by omega⟩))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (ww ⟨k.1 + 1, by omega⟩)) *
            ExteriorAlgebra.grassmannConjGen b
              (Sum.inr (ww ⟨k.1 + 1, by omega⟩)))).prod *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (ww ⟨0, hr⟩)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww ⟨0, hr⟩))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inl (wb ⟨r - 1, by omega⟩)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb ⟨r - 1, by omega⟩))) *
          (ExteriorAlgebra.grassmannConjGen b (Sum.inl bLeft) *
            ExteriorAlgebra.grassmannGen b (Sum.inr wRight))) := by
  rw [prod_blowupChain_grassmann_kasteleyn ε b hr wb ww (fun _ ↦ eRef) (fun _ ↦ eRef)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have heps : (ε.sign eRef : R) ^ (r - 1) * (ε.sign eRef : R) ^ r = (ε.sign eRef : R) := by
    rw [← pow_add, show r - 1 + r = 2 * (r - 1) + 1 by omega, pow_add, pow_mul, pow_one,
      sq, units_int_cast_sq_bg, one_pow, one_mul]
  let w0 : ((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) := Sum.inr (ww ⟨0, hr⟩)
  let br : ((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) := Sum.inl (wb ⟨r - 1, by omega⟩)
  let M : ExteriorAlgebra R V := (List.ofFn fun k : Fin (r - 1) ↦
    (ExteriorAlgebra.grassmannGen b (Sum.inl (wb ⟨k.1, by omega⟩)) *
      ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb ⟨k.1, by omega⟩))) *
    (ExteriorAlgebra.grassmannGen b (Sum.inr (ww ⟨k.1 + 1, by omega⟩)) *
      ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww ⟨k.1 + 1, by omega⟩)))).prod
  have hM_comm : Commute (ExteriorAlgebra.grassmannConjGen b (Sum.inl bLeft) *
      ExteriorAlgebra.grassmannGen b w0) M := by
    refine Commute.list_prod_right _ _ fun x hx ↦ ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact ((ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen b _ _ _).symm.mul_right
      (ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen b _ _ _).symm)
  have hc_w0 : Commute (ExteriorAlgebra.grassmannGen b w0 * ExteriorAlgebra.grassmannConjGen b w0)
      (ExteriorAlgebra.grassmannConjGen b (Sum.inl bLeft)) :=
    ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen b w0 w0 _
  have hc_br : Commute (ExteriorAlgebra.grassmannGen b br * ExteriorAlgebra.grassmannConjGen b br)
      (ExteriorAlgebra.grassmannConjGen b (Sum.inl bLeft)) :=
    ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen b br br _
  have hprod_alg : (ExteriorAlgebra.grassmannConjGen b (Sum.inl bLeft) *
        ExteriorAlgebra.grassmannGen b w0) *
      (M * (ExteriorAlgebra.grassmannConjGen b w0 * ExteriorAlgebra.grassmannGen b br)) *
      (ExteriorAlgebra.grassmannConjGen b br *
        ExteriorAlgebra.grassmannGen b (Sum.inr wRight)) =
      M * (ExteriorAlgebra.grassmannGen b w0 * ExteriorAlgebra.grassmannConjGen b w0) *
        (ExteriorAlgebra.grassmannGen b br * ExteriorAlgebra.grassmannConjGen b br) *
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl bLeft) *
          ExteriorAlgebra.grassmannGen b (Sum.inr wRight)) := by
    set gL := ExteriorAlgebra.grassmannConjGen b (Sum.inl bLeft)
    set gW := ExteriorAlgebra.grassmannGen b (Sum.inr wRight)
    set ψw := ExteriorAlgebra.grassmannGen b w0
    set ψbw := ExteriorAlgebra.grassmannConjGen b w0
    set ψb := ExteriorAlgebra.grassmannGen b br
    set ψbb := ExteriorAlgebra.grassmannConjGen b br
    calc
      (gL * ψw) * (M * (ψbw * ψb)) * (ψbb * gW)
        = ((gL * ψw) * M) * (ψbw * ψb) * (ψbb * gW) := by simp only [mul_assoc]
      _ = (M * (gL * ψw)) * (ψbw * ψb) * (ψbb * gW) := by rw [hM_comm.eq]
      _ = M * ((gL * (ψw * ψbw)) * (ψb * ψbb)) * gW := by simp only [mul_assoc]
      _ = M * (((ψw * ψbw) * gL) * (ψb * ψbb)) * gW := by rw [hc_w0.eq]
      _ = M * ((ψw * ψbw) * (gL * (ψb * ψbb))) * gW := by simp only [mul_assoc]
      _ = M * ((ψw * ψbw) * ((ψb * ψbb) * gL)) * gW := by rw [hc_br.eq]
      _ = M * (ψw * ψbw) * (ψb * ψbb) * (gL * gW) := by simp only [mul_assoc]
  rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul,
    smul_smul, hprod_alg]
  congr 1
  rw [mul_assoc ((-1 : R) ^ (r - 1)), heps]
  ring

/-- **Blowup alternating-cycle Grassmann sign identity**
(`lem:grassmann_equals_winding_blowup`, `main.tex:845–860`): on
`κ := (Γ.B × Fin N) ⊕ (Γ.W × Fin N)`, an alternating cycle of `m ≥ 1` steps extracts
`(-1)^(m + 1) * ∏ k, ε(eEven k) * ε(eOdd k)`. -/
theorem prod_alternatingCycle_grassmann_blowup
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (ε : KasteleynSigning Γ)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    {m : ℕ} (hm : 1 ≤ m) (wb : Fin m → Γ.B × Fin N) (ww : Fin m → Γ.W × Fin N)
    (eEven eOdd : Fin m → Γ.E) :
    (List.ofFn fun k : Fin m ↦
      ((-(ε.sign (eEven k) : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb k)) *
          ExteriorAlgebra.grassmannGen b
            (Sum.inr (ww ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩)))) *
      ((ε.sign (eOdd k) : R) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww k)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (wb k))))).prod =
      ((-1 : R) ^ (m + 1) *
        ∏ k : Fin m, (ε.sign (eEven k) : R) * (ε.sign (eOdd k) : R)) •
        (List.ofFn fun k : Fin m ↦
          (ExteriorAlgebra.grassmannGen b (Sum.inl (wb k)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb k))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (ww k)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww k)))).prod :=
  ExteriorAlgebra.prod_alternatingCycle_grassmann b hm (fun k ↦ Sum.inl (wb k))
    (fun k ↦ Sum.inr (ww k)) (fun k ↦ (ε.sign (eEven k) : R)) (fun k ↦ (ε.sign (eOdd k) : R))

/-- **Doubled-edge (`m = 1`) blowup Grassmann identity** (`main.tex:865–872`): when a single
blowup edge `(e, i, j)` appears in both the blowup matching and the reference matching, the two
opposite Grassmann factors multiply to `+1` times the paired vertex monomial. -/
theorem prod_doubledEdge_grassmann_blowup
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (ε : KasteleynSigning Γ)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    (e : Γ.E) (i j : Fin N) :
    ((-(ε.sign e : R)) •
      (ExteriorAlgebra.grassmannConjGen b (Sum.inl (Γ.blackEnd e, i)) *
        ExteriorAlgebra.grassmannGen b (Sum.inr (Γ.whiteEnd e, j)))) *
      ((ε.sign e : R) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (Γ.whiteEnd e, j)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (Γ.blackEnd e, i)))) =
      (ExteriorAlgebra.grassmannGen b (Sum.inl (Γ.blackEnd e, i)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inl (Γ.blackEnd e, i))) *
      (ExteriorAlgebra.grassmannGen b (Sum.inr (Γ.whiteEnd e, j)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inr (Γ.whiteEnd e, j))) := by
  have h := prod_alternatingCycle_grassmann_blowup ε b (m := 1) le_rfl
    (fun _ ↦ (Γ.blackEnd e, i)) (fun _ ↦ (Γ.whiteEnd e, j)) (fun _ ↦ e) (fun _ ↦ e)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.prod_univ_one, Nat.reduceAdd, neg_one_sq, units_int_cast_sq_bg, one_smul] at h
  exact h

/-- **Blowup winding-to-Grassmann sign matching** (`lem:grassmann_equals_winding_blowup`,
`main.tex:845–860`): for any blowup alternating cycle `C : BlowupAlternatingCycle Γ R₀ N m`,
the Grassmann cycle coefficient equals `(PoincareHopf.loopSpinSign (C.relativeWinding ε) : R)`,
where `C.relativeWinding ε` is the `PoincareHopf.relativeWinding` of the continuous Section II.B
vector field along `C`. -/
theorem alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign
    (R : Type*) [CommRing R] {Γ : BipartiteRibbonGraph.{u}} {R₀ : DimerCover Γ}
    (ε : KasteleynSigning Γ) {N m : ℕ} (C : BlowupAlternatingCycle Γ R₀ N m) :
    ((-1 : R) ^ (m + 1) *
      ∏ k : Fin m, (ε.sign (C.evenEdge k).1 : R) * (ε.sign (C.oddEdge k).1 : R)) =
      (PoincareHopf.loopSpinSign (C.relativeWinding ε) : R) := by
  have hZ := C.loopSpinSign_relativeWinding ε
  have hcast := congrArg (Int.castRingHom R) hZ
  simpa using hcast.symm

/-- **Blowup alternating-cycle Grassmann equals winding**
(`lem:grassmann_equals_winding_blowup`, `main.tex:845–860`): for any blowup alternating cycle
`C : BlowupAlternatingCycle Γ R₀ N m`, the Grassmann product along `C` equals
`(PoincareHopf.loopSpinSign (C.relativeWinding ε) : R)` times the ordered vertex monomial
`∏ k, (ψ_{b_k} ψ̄_{b_k})(ψ_{w_k} ψ̄_{w_k})`. -/
theorem prod_alternatingCycle_grassmann_blowup_eq_loopSpinSign
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {R₀ : DimerCover Γ} (ε : KasteleynSigning Γ) {N : ℕ}
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    {m : ℕ} (C : BlowupAlternatingCycle Γ R₀ N m) :
    (List.ofFn fun k : Fin m ↦
      ((-(ε.sign (C.evenEdge k).1 : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl (C.blackVert k)) *
          ExteriorAlgebra.grassmannGen b
            (Sum.inr (C.whiteVert ⟨(k.1 + 1) % m, Nat.mod_lt _ C.pos⟩)))) *
      ((ε.sign (C.oddEdge k).1 : R) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (C.whiteVert k)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (C.blackVert k))))).prod =
      (PoincareHopf.loopSpinSign (C.relativeWinding ε) : R) •
        (List.ofFn fun k : Fin m ↦
          (ExteriorAlgebra.grassmannGen b (Sum.inl (C.blackVert k)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (C.blackVert k))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (C.whiteVert k)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inr (C.whiteVert k)))).prod := by
  rw [prod_alternatingCycle_grassmann_blowup ε b C.pos C.blackVert C.whiteVert
    (fun k ↦ (C.evenEdge k).1) (fun k ↦ (C.oddEdge k).1),
    alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign R ε C]

private def blowupSumEquiv {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) :
    (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) ≃
      ((Fin (n * N) ⊕ Fin (n * N)) ⊕ (Fin (n * N) ⊕ Fin (n * N))) where
  toFun
    | Sum.inl (Sum.inl p) => Sum.inl (Sum.inl (finProdFinEquiv (bIdx.symm p.1, p.2)))
    | Sum.inl (Sum.inr q) => Sum.inr (Sum.inr (finProdFinEquiv (wIdx.symm q.1, q.2)))
    | Sum.inr (Sum.inl p) => Sum.inl (Sum.inr (finProdFinEquiv (bIdx.symm p.1, p.2)))
    | Sum.inr (Sum.inr q) => Sum.inr (Sum.inl (finProdFinEquiv (wIdx.symm q.1, q.2)))
  invFun
    | Sum.inl (Sum.inl k) =>
        let p := finProdFinEquiv.symm k
        Sum.inl (Sum.inl (bIdx p.1, p.2))
    | Sum.inl (Sum.inr k) =>
        let p := finProdFinEquiv.symm k
        Sum.inr (Sum.inl (bIdx p.1, p.2))
    | Sum.inr (Sum.inl k) =>
        let q := finProdFinEquiv.symm k
        Sum.inr (Sum.inr (wIdx q.1, q.2))
    | Sum.inr (Sum.inr k) =>
        let q := finProdFinEquiv.symm k
        Sum.inl (Sum.inr (wIdx q.1, q.2))
  left_inv := by rintro ((⟨b, i⟩ | ⟨w, j⟩) | (⟨b, i⟩ | ⟨w, j⟩)) <;> simp
  right_inv := by
    rintro ((k | k) | (k | k)) <;> dsimp <;>
      simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Blowup-matching Grassmann product `∏_{(b^(i), w^(j)) ∈ M} (-ε_{b,w} ψ̄_{b^(i)} ψ_{w^(j)})`
ordered along `finProdFinEquiv : Fin n × Fin N ≃ Fin (n * N)`. -/
noncomputable def blowupGrassmannProd {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    (M : BlowupMatching Γ N) (ε : KasteleynSigning Γ) : ExteriorAlgebra R V :=
  (List.ofFn fun idx : Fin (n * N) ↦
    let p := finProdFinEquiv.symm idx
    (-(ε.sign (M.blackEdge (bIdx p.1) p.2).1 : R)) •
      (ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2)) *
        ExteriorAlgebra.grassmannGen b (Sum.inr (M.toEquiv (bIdx p.1, p.2))))).prod

/-- Definitional unfolding of `blowupGrassmannProd`. -/
theorem blowupGrassmannProd_def {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    (M : BlowupMatching Γ N) (ε : KasteleynSigning Γ) :
    blowupGrassmannProd bIdx b M ε =
      (List.ofFn fun idx : Fin (n * N) ↦
        let p := finProdFinEquiv.symm idx
        (-(ε.sign (M.blackEdge (bIdx p.1) p.2).1 : R)) •
          (ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2)) *
            ExteriorAlgebra.grassmannGen b (Sum.inr (M.toEquiv (bIdx p.1, p.2))))).prod := by
  rfl

/-- Companion Grassmann product `∏_{idx} (ε_{e} ψ̄_{w^(j)} ψ_{b^(i)})` for the lifted reference
matching `R.liftBlowup N` in the auxiliary variables `(ψ̄_w, ψ_b)`. -/
noncomputable def refBlowupConjGrassmannProd {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) S V)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) : ExteriorAlgebra S V :=
  (List.ofFn fun idx : Fin (n * N) ↦
    let p := finProdFinEquiv.symm idx
    (ε.sign ((R.liftBlowup N).blackEdge (bIdx p.1) p.2).1 : S) •
      (ExteriorAlgebra.grassmannConjGen b (Sum.inr ((R.liftBlowup N).toEquiv (bIdx p.1, p.2))) *
        ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)))).prod

/-- Definitional unfolding of `refBlowupConjGrassmannProd`. -/
theorem refBlowupConjGrassmannProd_def {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) S V)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    refBlowupConjGrassmannProd bIdx b R ε =
      (List.ofFn fun idx : Fin (n * N) ↦
        let p := finProdFinEquiv.symm idx
        (ε.sign ((R.liftBlowup N).blackEdge (bIdx p.1) p.2).1 : S) •
          (ExteriorAlgebra.grassmannConjGen b
              (Sum.inr ((R.liftBlowup N).toEquiv (bIdx p.1, p.2))) *
            ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)))).prod := by
  rfl

/-- Permutation sign expansion of `blowupGrassmannProd`. -/
theorem blowupGrassmannProd_eq_perm_sign {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    (M : BlowupMatching Γ N) (ε : KasteleynSigning Γ) :
    blowupGrassmannProd bIdx b M ε =
      (((M.matchingPerm bIdx wIdx).sign : R) * ∏ x ∈ M.edges, (ε.sign x.1 : R)) •
        (List.ofFn fun idx : Fin (n * N) ↦
          let p := finProdFinEquiv.symm idx
          ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))).prod := by
  rw [blowupGrassmannProd_def]
  let σ : Equiv.Perm (Fin (n * N)) := finProdFinEquiv.permCongr (M.matchingPerm bIdx wIdx)
  have hflip : ∀ idx : Fin (n * N),
      (let p := finProdFinEquiv.symm idx
      (-(ε.sign (M.blackEdge (bIdx p.1) p.2).1 : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannGen b (Sum.inr (M.toEquiv (bIdx p.1, p.2))))) =
      (ε.sign (M.blackEdge (bIdx (finProdFinEquiv.symm idx).1)
          (finProdFinEquiv.symm idx).2).1 : R) •
        (ExteriorAlgebra.grassmannGen b
            (Sum.inr (wIdx (finProdFinEquiv.symm (σ idx)).1, (finProdFinEquiv.symm (σ idx)).2)) *
          ExteriorAlgebra.grassmannConjGen b
            (Sum.inl (bIdx (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))) :=
    fun idx ↦ by
      dsimp only
      let p := finProdFinEquiv.symm idx
      have hσ : finProdFinEquiv.symm (σ idx) = M.matchingPerm bIdx wIdx p := by
        simp [σ, p]
      have hw : (wIdx (M.matchingPerm bIdx wIdx p).1, (M.matchingPerm bIdx wIdx p).2) =
          M.toEquiv (bIdx p.1, p.2) := by
        rw [BlowupMatching.matchingPerm_apply, wIdx.apply_symm_apply]
      rw [hσ, hw, neg_smul, ← smul_neg]
      congr 1
      simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def]
      exact neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _)
  simp_rw [hflip, list_ofFn_smul_comm_bg]
  have hbw : (∏ p : Fin n × Fin N, (ε.sign (M.blackEdge (bIdx p.1) p.2).1 : R)) =
      ∏ q : Γ.B × Fin N, (ε.sign (M.blackEdge q.1 q.2).1 : R) := by
    have h := (Equiv.prodCongr bIdx (Equiv.refl (Fin N))).prod_comp
      (fun q : Γ.B × Fin N ↦ (ε.sign (M.blackEdge q.1 q.2).1 : R))
    simpa using h
  have hprod_eps : (∏ idx : Fin (n * N),
      (ε.sign (M.blackEdge (bIdx (finProdFinEquiv.symm idx).1)
        (finProdFinEquiv.symm idx).2).1 : R)) =
      ∏ x ∈ M.edges, (ε.sign x.1 : R) := by
    rw [finProdFinEquiv.symm.prod_comp (fun p : Fin n × Fin N ↦
      (ε.sign (M.blackEdge (bIdx p.1) p.2).1 : R)), hbw,
      prod_blackEdge_eq_prod_edges_bg M (fun x ↦ (ε.sign x.1 : R))]
  rw [hprod_eps]
  let b1 := b.reindex (blowupSumEquiv bIdx wIdx)
  have hperm := ExteriorAlgebra.list_prod_grassmannGen_mul_grassmannConjGen_perm b1
    (l := (List.finRange (n * N)).map Sum.inl)
    ((List.nodup_finRange (n * N)).map Sum.inl_injective)
    (σ.sumCongr (1 : Equiv.Perm (Fin (n * N)))) fun x hx ↦ by
      rcases x with i | j
      · exact absurd (List.mem_map_of_mem (List.mem_finRange i)) hx
      · rfl
  have hl1 : (((List.finRange (n * N)).map Sum.inl).map fun x ↦
      ExteriorAlgebra.grassmannGen b1 ((σ.sumCongr 1) x) *
      ExteriorAlgebra.grassmannConjGen b1 x) = List.ofFn fun idx : Fin (n * N) ↦
        ExteriorAlgebra.grassmannGen b
            (Sum.inr (wIdx (finProdFinEquiv.symm (σ idx)).1, (finProdFinEquiv.symm (σ idx)).2)) *
          ExteriorAlgebra.grassmannConjGen b
            (Sum.inl (bIdx (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) := by
    rw [List.ofFn_eq_map, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def, b1,
      Module.Basis.reindex_apply]; rfl
  have hl2 : (((List.finRange (n * N)).map Sum.inl).map fun x ↦
      ExteriorAlgebra.grassmannGen b1 x * ExteriorAlgebra.grassmannConjGen b1 x) =
      List.ofFn fun idx : Fin (n * N) ↦
        let p := finProdFinEquiv.symm idx
        ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2)) := by
    rw [List.ofFn_eq_map, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def, b1,
      Module.Basis.reindex_apply]; rfl
  rw [hl1, hl2, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one] at hperm
  have hsign : σ.sign = (M.matchingPerm bIdx wIdx).sign := Equiv.Perm.sign_permCongr _ _
  rw [hperm, hsign, smul_smul, mul_comm]

private theorem refBlowupConjGrassmannProd_eq_perm_sign
    {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) S V)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    refBlowupConjGrassmannProd bIdx b R ε =
      ((((R.liftBlowup N).matchingPerm bIdx wIdx).sign : S) *
          ∏ x ∈ (R.liftBlowup N).edges, (ε.sign x.1 : S)) •
        (List.ofFn fun idx : Fin (n * N) ↦
          let p := finProdFinEquiv.symm idx
          ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2)) *
            ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2))).prod := by
  rw [refBlowupConjGrassmannProd_def]
  let τ : Equiv.Perm (Fin (n * N)) :=
    finProdFinEquiv.permCongr ((R.liftBlowup N).matchingPerm bIdx wIdx)
  have hrw : ∀ idx : Fin (n * N),
      (let p := finProdFinEquiv.symm idx
      (ε.sign ((R.liftBlowup N).blackEdge (bIdx p.1) p.2).1 : S) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr ((R.liftBlowup N).toEquiv (bIdx p.1, p.2))) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)))) =
      (ε.sign ((R.liftBlowup N).blackEdge (bIdx (finProdFinEquiv.symm idx).1)
          (finProdFinEquiv.symm idx).2).1 : S) •
        (ExteriorAlgebra.grassmannConjGen b
            (Sum.inr (wIdx (finProdFinEquiv.symm (τ idx)).1, (finProdFinEquiv.symm (τ idx)).2)) *
          ExteriorAlgebra.grassmannGen b
            (Sum.inl (bIdx (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))) :=
    fun idx ↦ by
      dsimp only
      let p := finProdFinEquiv.symm idx
      have hτ : finProdFinEquiv.symm (τ idx) = (R.liftBlowup N).matchingPerm bIdx wIdx p := by
        simp [τ, p]
      have hw : (wIdx ((R.liftBlowup N).matchingPerm bIdx wIdx p).1,
          ((R.liftBlowup N).matchingPerm bIdx wIdx p).2) =
          (R.liftBlowup N).toEquiv (bIdx p.1, p.2) := by
        rw [BlowupMatching.matchingPerm_apply, wIdx.apply_symm_apply]
      rw [hτ, hw]
  simp_rw [hrw, list_ofFn_smul_comm_bg]
  have hbw : (∏ p : Fin n × Fin N,
        (ε.sign ((R.liftBlowup N).blackEdge (bIdx p.1) p.2).1 : S)) =
      ∏ q : Γ.B × Fin N, (ε.sign ((R.liftBlowup N).blackEdge q.1 q.2).1 : S) := by
    have h := (Equiv.prodCongr bIdx (Equiv.refl (Fin N))).prod_comp
      (fun q : Γ.B × Fin N ↦ (ε.sign ((R.liftBlowup N).blackEdge q.1 q.2).1 : S))
    simpa using h
  have hprod_eps : (∏ idx : Fin (n * N),
      (ε.sign ((R.liftBlowup N).blackEdge (bIdx (finProdFinEquiv.symm idx).1)
        (finProdFinEquiv.symm idx).2).1 : S)) =
      ∏ x ∈ (R.liftBlowup N).edges, (ε.sign x.1 : S) := by
    rw [finProdFinEquiv.symm.prod_comp (fun p : Fin n × Fin N ↦
      (ε.sign ((R.liftBlowup N).blackEdge (bIdx p.1) p.2).1 : S)), hbw,
      prod_blackEdge_eq_prod_edges_bg (R.liftBlowup N) (fun x ↦ (ε.sign x.1 : S))]
  rw [hprod_eps]
  let b1 := b.reindex (blowupSumEquiv bIdx wIdx)
  have hperm := ExteriorAlgebra.list_prod_grassmannGen_mul_grassmannConjGen_perm b1
    (l := (List.finRange (n * N)).map Sum.inr)
    ((List.nodup_finRange (n * N)).map Sum.inr_injective)
    ((1 : Equiv.Perm (Fin (n * N))).sumCongr τ) fun x hx ↦ by
      rcases x with i | j
      · rfl
      · exact absurd (List.mem_map_of_mem (List.mem_finRange j)) hx
  have hl1 : (((List.finRange (n * N)).map Sum.inr).map fun x ↦
      ExteriorAlgebra.grassmannGen b1 (((1 : Equiv.Perm (Fin (n * N))).sumCongr τ) x) *
      ExteriorAlgebra.grassmannConjGen b1 x) = List.ofFn fun idx : Fin (n * N) ↦
        ExteriorAlgebra.grassmannConjGen b
            (Sum.inr (wIdx (finProdFinEquiv.symm (τ idx)).1, (finProdFinEquiv.symm (τ idx)).2)) *
          ExteriorAlgebra.grassmannGen b
            (Sum.inl (bIdx (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) := by
    rw [List.ofFn_eq_map, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def, b1,
      Module.Basis.reindex_apply]; rfl
  have hl2 : (((List.finRange (n * N)).map Sum.inr).map fun x ↦
      ExteriorAlgebra.grassmannGen b1 x * ExteriorAlgebra.grassmannConjGen b1 x) =
      List.ofFn fun idx : Fin (n * N) ↦
        let p := finProdFinEquiv.symm idx
        ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)) := by
    rw [List.ofFn_eq_map, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def, b1,
      Module.Basis.reindex_apply]; rfl
  rw [hl1, hl2, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul] at hperm
  have hsign : τ.sign = ((R.liftBlowup N).matchingPerm bIdx wIdx).sign :=
    Equiv.Perm.sign_permCongr _ _
  rw [hperm, hsign, smul_smul, mul_comm]

private lemma list_ofFn_pair_reorder_bg {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V) :
    (List.ofFn fun idx : Fin (n * N) ↦
        let p := finProdFinEquiv.symm idx
        ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))).prod *
      (List.ofFn fun idx : Fin (n * N) ↦
        let p := finProdFinEquiv.symm idx
        ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2))).prod =
      (List.ofFn fun idx : Fin (n * N) ↦
        let p := finProdFinEquiv.symm idx
        (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))) *
        (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2)))).prod := by
  have hstep : ∀ idx : Fin (n * N),
      let p := finProdFinEquiv.symm idx
      (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))) *
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2))) =
        (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))) *
        (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2))) := fun idx ↦ by
    dsimp only
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def]
    let p := finProdFinEquiv.symm idx
    set a := ExteriorAlgebra.ι R (b (Sum.inr (Sum.inr (wIdx p.1, p.2))))
    set b' := ExteriorAlgebra.ι R (b (Sum.inl (Sum.inl (bIdx p.1, p.2))))
    set c := ExteriorAlgebra.ι R (b (Sum.inl (Sum.inr (wIdx p.1, p.2))))
    set d := ExteriorAlgebra.ι R (b (Sum.inr (Sum.inl (bIdx p.1, p.2))))
    have hbc : b' * c = -(c * b') :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have hbd : b' * d = -(d * b') :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have hc : Commute (a * c) (d * b') := ExteriorAlgebra.commute_ι_mul_ι _ _ _
    rw [← mul_assoc (a * b') c d, mul_assoc a b' c, hbc, mul_neg, neg_mul, ← mul_assoc a c b',
      mul_assoc (a * c) b' d, hbd, mul_neg, neg_neg, hc.eq]
  rw [← list_ofFn_mul_of_comm_bg (n * N) _ _ (fun _ _ ↦ by
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def]
    exact ExteriorAlgebra.commute_ι_mul_ι _ _ _)]
  congr 1; congr 1; funext idx; exact hstep idx

private lemma coe_finset_prod_center_bg {R V α : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (s : Finset α) (f : α → Subalgebra.center R (ExteriorAlgebra R V))
    (hcomm : (↑s : Set α).Pairwise fun i j ↦ Commute (f i : ExteriorAlgebra R V) (f j)) :
    ((∏ i ∈ s, f i : Subalgebra.center R (ExteriorAlgebra R V)) : ExteriorAlgebra R V) =
      s.noncommProd (fun i ↦ (f i : ExteriorAlgebra R V)) hcomm := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Subalgebra.coe_mul, ih]

private lemma list_ofFn_prod_eq_noncommProd_univ_bg {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B)
    (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) R V)
    {hcomm : (↑(Finset.univ : Finset ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) :
        Set ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))).Pairwise fun i j ↦
      Commute (ExteriorAlgebra.grassmannGen b i * ExteriorAlgebra.grassmannConjGen b i)
        (ExteriorAlgebra.grassmannGen b j * ExteriorAlgebra.grassmannConjGen b j)} :
    (List.ofFn fun idx : Fin (n * N) ↦
      let p := finProdFinEquiv.symm idx
      (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))) *
      (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2)))).prod =
      Finset.univ.noncommProd (fun v : (Γ.B × Fin N) ⊕ (Γ.W × Fin N) ↦
        ExteriorAlgebra.grassmannGen b v * ExteriorAlgebra.grassmannConjGen b v) hcomm := by
  classical
  let C := Subalgebra.center R (ExteriorAlgebra R V)
  let c : ((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) → C := fun v ↦
    ⟨ExteriorAlgebra.grassmannGen b v * ExteriorAlgebra.grassmannConjGen b v,
      Subalgebra.mem_center_iff.mpr fun x ↦
        (ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen b v v x).symm⟩
  have hprod_coe : ∀ l : List C, (l.map Subtype.val).prod = (l.prod : ExteriorAlgebra R V) :=
    fun l ↦ by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.prod_cons, Subalgebra.coe_mul, ih]
  have h1 : (List.ofFn fun idx : Fin (n * N) ↦
      let p := finProdFinEquiv.symm idx
      (c (Sum.inl (bIdx p.1, p.2)) : ExteriorAlgebra R V) * c (Sum.inr (wIdx p.1, p.2))).prod =
      ((∏ idx : Fin (n * N),
        let p := finProdFinEquiv.symm idx
        c (Sum.inl (bIdx p.1, p.2)) * c (Sum.inr (wIdx p.1, p.2)) : C) :
        ExteriorAlgebra R V) := by
    have hmap : (List.ofFn fun idx : Fin (n * N) ↦
        let p := finProdFinEquiv.symm idx
        (c (Sum.inl (bIdx p.1, p.2)) : ExteriorAlgebra R V) * c (Sum.inr (wIdx p.1, p.2))).prod =
        ((List.ofFn fun idx : Fin (n * N) ↦
          let p := finProdFinEquiv.symm idx
          c (Sum.inl (bIdx p.1, p.2)) * c (Sum.inr (wIdx p.1, p.2))).prod :
          ExteriorAlgebra R V) := by
      rw [← hprod_coe, List.map_ofFn]; simp only [Function.comp_def, Subalgebra.coe_mul]
    rw [hmap, List.ofFn_eq_map, Fin.prod_univ_def]
  have hb_prod : (∏ p : Fin n × Fin N, c (Sum.inl (bIdx p.1, p.2))) =
      ∏ q : Γ.B × Fin N, c (Sum.inl q) := by
    have h := (Equiv.prodCongr bIdx (Equiv.refl (Fin N))).prod_comp
      (fun q : Γ.B × Fin N ↦ c (Sum.inl q))
    simpa [Prod.map] using h
  have hw_prod : (∏ p : Fin n × Fin N, c (Sum.inr (wIdx p.1, p.2))) =
      ∏ q : Γ.W × Fin N, c (Sum.inr q) := by
    have h := (Equiv.prodCongr wIdx (Equiv.refl (Fin N))).prod_comp
      (fun q : Γ.W × Fin N ↦ c (Sum.inr q))
    simpa [Prod.map] using h
  have hprodC : (∏ idx : Fin (n * N),
      let p := finProdFinEquiv.symm idx
      c (Sum.inl (bIdx p.1, p.2)) * c (Sum.inr (wIdx p.1, p.2))) =
      ∏ v : (Γ.B × Fin N) ⊕ (Γ.W × Fin N), c v := by
    rw [finProdFinEquiv.symm.prod_comp (fun p : Fin n × Fin N ↦
      c (Sum.inl (bIdx p.1, p.2)) * c (Sum.inr (wIdx p.1, p.2))), Finset.prod_mul_distrib,
      hb_prod, hw_prod, Fintype.prod_sum_type]
  change (List.ofFn fun idx : Fin (n * N) ↦
    let p := finProdFinEquiv.symm idx
    (c (Sum.inl (bIdx p.1, p.2)) : ExteriorAlgebra R V) * c (Sum.inr (wIdx p.1, p.2))).prod = _
  rw [h1, hprodC]; exact coe_finset_prod_center_bg Finset.univ c hcomm

/-- **Global blowup Grassmann sign identity** (`eq:higher_rank_grassmann_sign_claim`, Eq. (38),
`main.tex:827–833`): `blowupGrassmannProd` equals the global reference sign `refSignN` times
`(-1)^s = M.blowupSign R.ciliation * (-1)^q_η([M ⊔ ℛ̃])` times the ordered Grassmann monomial. -/
theorem blowupGrassmannProd_eq_refSignN_mul_monomial
    {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) S V)
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    blowupGrassmannProd bIdx b M ε =
      ((refSignN bIdx wIdx R N ε : S) * (M.blowupSign R.ciliation : S) *
        (-1 : S) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val) •
        (List.ofFn fun idx : Fin (n * N) ↦
          let p := finProdFinEquiv.symm idx
          ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))).prod := by
  rw [blowupGrassmannProd_eq_perm_sign bIdx wIdx b M ε]
  have hfac := congrArg (Units.coeHom ℤ) (kasteleyn_blowupMatching_sign_eq bIdx wIdx M R ε)
  have hS := congrArg (Int.castRingHom S) hfac
  simp only [Units.coeHom_apply, map_mul, map_pow, Int.coe_castRingHom] at hS
  have hprod : (∏ x ∈ M.edges, (ε.sign x.1 : S)) =
      ((∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : S) := (units_int_cast_prod_bg S M.edges _).symm
  have hprodR : (∏ e ∈ R.edges, (ε.sign e : S)) =
      ((∏ e ∈ R.edges, ε.sign e : ℤˣ) : S) := (units_int_cast_prod_bg S R.edges _).symm
  rw [hprod]
  change (((M.matchingPerm bIdx wIdx).sign : S) * ((∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : S)) • _ = _
  rw [← units_int_cast_mul_bg]
  have hcast : (((M.matchingPerm bIdx wIdx).sign * ∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : S) =
      (refSignN bIdx wIdx R N ε : S) * (M.blowupSign R.ciliation : S) *
        (-1 : S) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
    rw [refSignN_def, units_int_cast_pow_bg, units_int_cast_mul_bg,
      units_int_cast_prod_bg, M.blowupSign_def]
    simpa [← hprodR, mul_assoc] using hS
  rw [hcast]

/-- **Blowup-pair Grassmann identity** (`main.tex:827–836`, `920–957`): multiplying
`blowupGrassmannProd` for `M` and `refBlowupConjGrassmannProd` for `R` cancels `refSignN` and
reproduces `(-1)^s = M.blowupSign R.ciliation * (-1)^q_η([M ⊔ ℛ̃])` times the ordered top
monomial on `(Γ.B × Fin N) ⊕ (Γ.W × Fin N)`. -/
theorem blowupPairGrassmann_eq_sign {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) S V)
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    blowupGrassmannProd bIdx b M ε * refBlowupConjGrassmannProd bIdx b R ε =
      ((M.blowupSign R.ciliation : S) *
        (-1 : S) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val) •
        (List.ofFn fun idx : Fin (n * N) ↦
          let p := finProdFinEquiv.symm idx
          (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2)))).prod := by
  rw [blowupGrassmannProd_eq_perm_sign bIdx wIdx b M ε,
    refBlowupConjGrassmannProd_eq_perm_sign bIdx wIdx b R ε, smul_mul_smul_comm,
    list_ofFn_pair_reorder_bg bIdx wIdx b]
  congr 1
  have hfac := kasteleyn_blowupMatching_sign_eq bIdx wIdx M R ε
  have href := kasteleyn_liftBlowup_sign_eq (N := N) bIdx wIdx R ε
  have hMprod : (∏ x ∈ M.edges, (ε.sign x.1 : S)) =
      ((∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : S) := (units_int_cast_prod_bg S M.edges _).symm
  have hRprod : (∏ x ∈ (R.liftBlowup N).edges, (ε.sign x.1 : S)) =
      ((∏ x ∈ (R.liftBlowup N).edges, ε.sign x.1 : ℤˣ) : S) :=
    (units_int_cast_prod_bg S (R.liftBlowup N).edges _).symm
  rw [hMprod, hRprod]
  have hmul : (((M.matchingPerm bIdx wIdx).sign : S) * ((∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : S)) *
      ((((R.liftBlowup N).matchingPerm bIdx wIdx).sign : S) *
        ((∏ x ∈ (R.liftBlowup N).edges, ε.sign x.1 : ℤˣ) : S)) =
      (((((M.matchingPerm bIdx wIdx).sign * ∏ x ∈ M.edges, ε.sign x.1) *
        (((R.liftBlowup N).matchingPerm bIdx wIdx).sign *
          ∏ x ∈ (R.liftBlowup N).edges, ε.sign x.1)) : ℤˣ) : S) := by
    simp only [units_int_cast_mul_bg]
  rw [hmul, hfac, href]
  let u : ℤˣ := (R.matchingPerm bIdx wIdx).sign * ∏ e ∈ R.edges, ε.sign e
  have hu_sq : u ^ N * u ^ N = 1 := by
    rw [← mul_pow, show u * u = 1 from by rcases Int.units_eq_one_or u with h | h <;> simp [h],
      one_pow]
  have hu_eq : ((u ^ N * M.blowupSignUnits R.ciliation *
      (-1 : ℤˣ) ^
        (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val) * u ^ N) =
      M.blowupSignUnits R.ciliation *
        (-1 : ℤˣ) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
    rw [mul_comm _ (u ^ N), ← mul_assoc, ← mul_assoc, hu_sq, one_mul]
  rw [hu_eq, units_int_cast_mul_bg, M.blowupSign_def, units_int_cast_pow_bg]
  simp

/-- **Blowup-pair Berezin evaluation**: the paired Berezin integral of
`blowupGrassmannProd bIdx b M ε * refBlowupConjGrassmannProd bIdx b R ε` evaluates to
`(-1)^s = M.blowupSign R.ciliation * (-1)^q_η([M ⊔ ℛ̃])`. -/
theorem berezinIntegral_blowupPairGrassmann_eq_sign
    {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) S V)
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ExteriorAlgebra.berezinPairInt b
        (blowupGrassmannProd bIdx b M ε * refBlowupConjGrassmannProd bIdx b R ε) =
      (M.blowupSign R.ciliation : S) *
        (-1 : S) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
  have hcomm : (↑(Finset.univ : Finset ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) :
      Set ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))).Pairwise fun i j ↦
      Commute (ExteriorAlgebra.grassmannGen b i * ExteriorAlgebra.grassmannConjGen b i)
        (ExteriorAlgebra.grassmannGen b j * ExteriorAlgebra.grassmannConjGen b j) :=
    fun i _ _ _ _ ↦ ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen b i i _
  rw [blowupPairGrassmann_eq_sign bIdx wIdx b M R ε, map_smul,
    list_ofFn_prod_eq_noncommProd_univ_bg bIdx wIdx b (hcomm := hcomm),
    ExteriorAlgebra.berezinPairInt_prod_univ b, smul_eq_mul, mul_one]

/-- **Exponential Berezin integral representation of `det(K_η(Φ))`** over any `ℚ`-algebra `S`
(`main.tex:825–835`, Prop. `\ref{prop:grassmanInt_equals_det}`). -/
theorem berezinIntegral_twistedKasteleyn_nilpotentExp_eq_det
    {S V : Type*} [CommRing S] [Algebra ℚ S] [AddCommGroup V] [Module S V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis ((Fin n × Fin N) ⊕ (Fin n × Fin N)) S V)
    (ε : KasteleynSigning Γ) (Φ : GraphConnection Γ N S) :
    ExteriorAlgebra.berezinPairInt b
      (ExteriorAlgebra.nilpotentExp (R := S)
        (-(∑ e : Γ.E, ∑ i : Fin N, ∑ j : Fin N,
          ((ε.sign e : S) * Φ e i j) •
            (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd e), i) *
              ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd e), j))))) =
      (twistedKasteleynMatrix S ε bIdx wIdx Φ).det := by
  have hsum : (∑ e : Γ.E, ∑ i : Fin N, ∑ j : Fin N,
      ((ε.sign e : S) * Φ e i j) •
        (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd e), i) *
          ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd e), j))) =
      ∑ p : Fin n × Fin N, ∑ q : Fin n × Fin N,
        (twistedKasteleynMatrix S ε bIdx wIdx Φ p q) •
          (ExteriorAlgebra.grassmannConjGen b p * ExteriorAlgebra.grassmannGen b q) := by
    rw [← Fintype.sum_prod_type (f := fun pq : (Fin n × Fin N) × (Fin n × Fin N) ↦
      (twistedKasteleynMatrix S ε bIdx wIdx Φ pq.1 pq.2) •
        (ExteriorAlgebra.grassmannConjGen b pq.1 * ExteriorAlgebra.grassmannGen b pq.2))]
    have hprod_sum : (∑ e : Γ.E, ∑ i : Fin N, ∑ j : Fin N,
        ((ε.sign e : S) * Φ e i j) •
          (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd e), i) *
            ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd e), j))) =
        ∑ t : Γ.E × Fin N × Fin N, ((ε.sign t.1 : S) * Φ t.1 t.2.1 t.2.2) •
          (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd t.1), t.2.1) *
            ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd t.1), t.2.2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      exact (Fintype.sum_prod_type fun y : Fin N × Fin N ↦
        ((ε.sign e : S) * Φ e y.1 y.2) •
          (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd e), y.1) *
            ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd e), y.2))).symm
    rw [hprod_sum]
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Γ.E × Fin N × Fin N))
      (fun t : Γ.E × Fin N × Fin N ↦
        ((bIdx.symm (Γ.blackEnd t.1), t.2.1), (wIdx.symm (Γ.whiteEnd t.1), t.2.2)))
      (fun t : Γ.E × Fin N × Fin N ↦ ((ε.sign t.1 : S) * Φ t.1 t.2.1 t.2.2) •
        (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd t.1), t.2.1) *
          ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd t.1), t.2.2)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun ⟨⟨k, a⟩, ⟨l, c⟩⟩ _ ↦ ?_
    rw [twistedKasteleynMatrix_apply, Finset.sum_smul]
    refine Finset.sum_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
      (fun e he ↦ ⟨(e, a, c), ?_, rfl⟩) (fun t ht ↦ ?_)
    · have hf := (Finset.mem_filter.mp ht).2
      have hk := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.1.1) hf
      have hl := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.2.1) hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hl⟩
    · have hf₁ := (Finset.mem_filter.mp ht₁).2
      have hf₂ := (Finset.mem_filter.mp ht₂).2
      have ha₁ := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.1.2) hf₁
      have ha₂ := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.1.2) hf₂
      have hc₁ := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.2.2) hf₁
      have hc₂ := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.2.2) hf₂
      exact Prod.ext h (Prod.ext (ha₁.trans ha₂.symm) (hc₁.trans hc₂.symm))
    · obtain ⟨hk, hl⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext (Prod.ext hk rfl) (Prod.ext hl rfl)⟩
    · have hf := (Finset.mem_filter.mp ht).2
      have hk := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.1.1) hf
      have ha := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.1.2) hf
      have hl := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.2.1) hf
      have hc := congrArg (fun z : (Fin n × Fin N) × (Fin n × Fin N) ↦ z.2.2) hf
      dsimp only at hk ha hl hc ⊢
      rw [hk, ha, hl, hc]
  rw [hsum, berezinIntegral_nilpotentExp_eq_det]

private lemma prod_loopSpinSign_racetrack_kasteleyn_cast_bg (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (ε : KasteleynSigning Γ) :
    (M.blowupSign R.ciliation : S) *
        (-1 : S) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val =
      ∏ C ∈ racetrackLoops M R,
        (PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) : S) := by
  have hspin := congrArg (Int.castRingHom S) (prod_loopSpinSign_racetrack_kasteleyn M R ε)
  simp only [map_prod, map_mul, map_pow, map_neg, map_one, Int.coe_castRingHom] at hspin
  rw [hspin, mul_comm]

/-- **Racetrack-loop Grassmann pair identity** (`main.tex:827–836`, `920–957`): rewrites the
scalar sign factor of `blowupPairGrassmann_eq_sign` via `prod_loopSpinSign_racetrack_kasteleyn` as
`∏ C ∈ racetrackLoops M R, (PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) : S)`. -/
theorem blowupPairGrassmann_eq_racetrackLoops_sign {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) S V)
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    blowupGrassmannProd bIdx b M ε * refBlowupConjGrassmannProd bIdx b R ε =
      (∏ C ∈ racetrackLoops M R,
        (PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) : S)) •
        (List.ofFn fun idx : Fin (n * N) ↦
          let p := finProdFinEquiv.symm idx
          (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx p.1, p.2)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx p.1, p.2))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx p.1, p.2)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx p.1, p.2)))).prod := by
  rw [blowupPairGrassmann_eq_sign bIdx wIdx b M R ε,
    prod_loopSpinSign_racetrack_kasteleyn_cast_bg S M R ε]

/-- **Racetrack-loop Berezin pair evaluation** (`main.tex:920–957`): evaluates the paired Berezin
integral `ExteriorAlgebra.berezinPairInt b (blowupGrassmannProd bIdx b M ε *
refBlowupConjGrassmannProd bIdx b R ε)` directly to the racetrack loop spin-sign product
`∏ C ∈ racetrackLoops M R, (PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) : S)`. -/
theorem berezinIntegral_blowupPairGrassmann_eq_racetrackLoops_sign
    {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis
      (((Γ.B × Fin N) ⊕ (Γ.W × Fin N)) ⊕ ((Γ.B × Fin N) ⊕ (Γ.W × Fin N))) S V)
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ExteriorAlgebra.berezinPairInt b
        (blowupGrassmannProd bIdx b M ε * refBlowupConjGrassmannProd bIdx b R ε) =
      ∏ C ∈ racetrackLoops M R,
        (PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) : S) := by
  rw [berezinIntegral_blowupPairGrassmann_eq_sign bIdx wIdx b M R ε,
    prod_loopSpinSign_racetrack_kasteleyn_cast_bg S M R ε]

/-- **Racetrack-loop formulation of the Rank-$N$ Kasteleyn theorem** (`main.tex:657–687`,
`920–957`): expresses `(twistedKasteleynMatrix S ε bIdx wIdx Φ).det` in terms of the racetrack
alternating-loop spin-sign products
`∏ C ∈ racetrackLoops M R, (PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) : S)`. -/
theorem det_twistedKasteleynMatrix_eq_spin_sum_racetrackLoops (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) (Φ : GraphConnection Γ N S) :
    (twistedKasteleynMatrix S ε bIdx wIdx Φ).det =
      (refSignN bIdx wIdx R N ε : S) *
        ∑ m : Multiweb Γ N,
          ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦ M.toMultiweb = m),
            (∏ C ∈ racetrackLoops M R,
              (PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) : S)) *
              M.connectionWeight Φ := by
  rw [det_twistedKasteleynMatrix_eq_spin_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [spinBlowupMultiwebTrace_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [prod_loopSpinSign_racetrack_kasteleyn_cast_bg S M R ε]

end BlowupGrassmann

/-! ### Non-Vacuity Verification on `torusDessin` -/

section TorusNonVacuity

private lemma torusDessin_black_uniq_bg (b₁ b₂ : BipartiteRibbonGraph.torusDessin.B) :
    b₁ = b₂ :=
  (Fintype.card_le_one_iff.mp BipartiteRibbonGraph.card_B_torusDessin.le) b₁ b₂

private lemma torusDessin_white_uniq_bg (w₁ w₂ : BipartiteRibbonGraph.torusDessin.W) :
    w₁ = w₂ :=
  (Fintype.card_le_one_iff.mp BipartiteRibbonGraph.card_W_torusDessin.le) w₁ w₂

/-- Non-vacuity check on `torusDessin`: constructs an explicit rank-2 `BlowupAlternatingCycle` of
half-length `m = 2` on `torusRefDimer` with `relativeWinding torusOddSigning = 1`,
`PoincareHopf.loopSpinSign = 1`, and matching Grassmann cycle coefficient via
`alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign`. -/
theorem blowupAlternatingCycle_torusDessin_verification :
    ∃ C : BlowupAlternatingCycle BipartiteRibbonGraph.torusDessin torusRefDimer 2 2,
      C.relativeWinding torusOddSigning = 1 ∧
      PoincareHopf.loopSpinSign (C.relativeWinding torusOddSigning) = 1 ∧
      ((-1 : ℤ) ^ 3 * ∏ k : Fin 2, (torusOddSigning.sign (C.evenEdge k).1 : ℤ) *
        (torusOddSigning.sign (C.oddEdge k).1 : ℤ)) = 1 := by
  let b₀ := BipartiteRibbonGraph.torusDessin.blackEnd (0 : Fin 4)
  let w₀ := BipartiteRibbonGraph.torusDessin.whiteEnd (0 : Fin 4)
  let eEven : Fin 2 → BlowupEdge BipartiteRibbonGraph.torusDessin 2 :=
    ![((0 : Fin 4), (0 : Fin 2), (1 : Fin 2)), ((1 : Fin 4), (1 : Fin 2), (0 : Fin 2))]
  let C : BlowupAlternatingCycle BipartiteRibbonGraph.torusDessin torusRefDimer 2 2 :=
    { pos := by decide
      blackVert := fun k ↦ (b₀, k)
      whiteVert := fun k ↦ (w₀, k)
      black_inj := fun _ _ h ↦ congrArg Prod.snd h
      white_inj := fun _ _ h ↦ congrArg Prod.snd h
      oddEdge := fun k ↦ ((0 : Fin 4), k, k)
      evenEdge := eEven
      odd_mem := fun _ ↦ (torusRefDimer.mem_liftBlowup_edges 2).mpr
        ⟨torusRefDimer_edges ▸ Finset.mem_singleton_self (0 : Fin 4), rfl⟩
      blackEnd_odd := fun _ ↦ rfl
      whiteEnd_odd := fun _ ↦ rfl
      blackEnd_even := fun k ↦ match k with
        | ⟨0, _⟩ => Prod.ext (torusDessin_black_uniq_bg _ _) (Fin.ext (by simp [eEven]))
        | ⟨1, _⟩ => Prod.ext (torusDessin_black_uniq_bg _ _) (Fin.ext (by simp [eEven]))
      whiteEnd_even := fun k ↦ match k with
        | ⟨0, _⟩ => Prod.ext (torusDessin_white_uniq_bg _ _) (Fin.ext (by simp [eEven]))
        | ⟨1, _⟩ => Prod.ext (torusDessin_white_uniq_bg _ _) (Fin.ext (by simp [eEven])) }
  have hrw : C.relativeWinding torusOddSigning = 1 := by
    rw [BlowupAlternatingCycle.relativeWinding_eq]
    have hs_odd : ∀ k : Fin 2, torusOddSigning.sign (C.oddEdge k).1 = (1 : ℤˣ) := fun _ ↦
      torusOddSigning_sign 0
    have hs_even : ∀ k : Fin 2,
        torusOddSigning.sign (C.evenEdge k).1 = ![(1 : ℤˣ), -1] k := fun k ↦ by
      match k with
      | ⟨0, _⟩ => exact torusOddSigning_sign 0
      | ⟨1, _⟩ => exact torusOddSigning_sign 1
    simp only [hs_odd, hs_even]
    decide
  have hm := alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign ℤ torusOddSigning C
  have hs : PoincareHopf.loopSpinSign 1 = 1 := by rw [PoincareHopf.loopSpinSign_def]; decide
  exact ⟨C, hrw, hrw ▸ hs, hm.trans (hrw ▸ hs)⟩

end TorusNonVacuity

end Papers.arxiv_2408_12066
end
