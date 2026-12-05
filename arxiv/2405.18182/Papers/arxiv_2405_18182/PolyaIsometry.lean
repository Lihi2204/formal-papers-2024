module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Drawing with Distance",
   arXiv:2405.18182, https://arxiv.org/abs/2405.18182, DOI:
   https://doi.org/10.46298/lmcs-21(2:11)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18182.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pólya Drawing Channel and Isometry Theorem

This module formalizes the Pólya multiset drawing channel `polya` (draw-add urn sampling), its
multichoose Vandermonde normalization, preservation of frequentist learning `flrn`, the auxiliary
projection-store-add channel `projStoreAdd`, its $K$-fold Kleisli iteration `projStoreAddIter`,
sequence Pólya `seqPolya`, their exact Lipschitz constants, the factorization of `polya` through
`arr`, `seqPolya`, and `acc`, and the main theorem that Pólya drawing is an isometry for the
Kantorovich metric under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_18182.add_mul_multichoose`,
  `Papers.arxiv_2405_18182.multichoose_succ_mul`,
  `Papers.arxiv_2405_18182.multichoose_pos`,
  `Papers.arxiv_2405_18182.sum_prod_multichoose_eq`: multichoose absorption identities,
  strict positivity, and multiset Vandermonde normalization.
- `Papers.arxiv_2405_18182.polya`: the $K$-draw Pólya distribution on `KantorovichSym K X`
  from a nonempty urn $\upsilon : \mathrm{KantorovichSym}\,L\,X$ ($L > 0$).
- `Papers.arxiv_2405_18182.polyaFlrnProp`: pushing `polya K υ` forward along Kleisli
  frequentist learning recovers `flrn υ` ($K, L > 0$).
- `Papers.arxiv_2405_18182.projStoreAdd`,
  `Papers.arxiv_2405_18182.projStoreAddIter`,
  `Papers.arxiv_2405_18182.projStoreAddZero`,
  `Papers.arxiv_2405_18182.seqPolya`: the projection-store-add Markov channel, its $K$-fold
  Kleisli iteration, empty-store specialization, and sequence Pólya channel, together with
  Lipschitz bounds `projStoreAddLem_one`, `projStoreAddLem_many`,
  `lipschitzWith_projStoreAddZero`, `lipschitzWith_seqPolya`, tensor decomposition
  `projStoreAddZero_eq_pure_prodWithLp`, accumulation bridge `map_acc_seqPolya`, and channel
  factorizations `projStoreAddLem_iter` and `polya_eq_kleisliComp`.
- `Papers.arxiv_2405_18182.lipschitzWith_polya`,
  `Papers.arxiv_2405_18182.polyaIsomThm`,
  `Papers.arxiv_2405_18182.dist_polya`,
  `Papers.arxiv_2405_18182.wassersteinDist_polya`: $1$-Lipschitzness (shortness) for all
  $K \ge 0$ and Kantorovich isometry of `polya K` for $K, L > 0$.

## Source correspondence

Source file: `draw-isometries-journal.tex` (`arXiv:2405.18182`),
`\label{PolyaSec}` (L3895–4310):
- `\eqref{PolyaEqn}` (L3909–3926): `add_mul_multichoose`, `multichoose_succ_mul`,
  `multichoose_pos`, `sum_prod_multichoose_eq`, `polya`, `polya_apply`, `mem_supp_polya_iff`,
  `supp_polya`.
- `\label{PolyaFlrnProp}` (L3932–3982): `polyaFlrnProp`.
- `\label{ProjStoreAddLem}`, `\eqref{ProjStoreAddEqn}` (L3992–4243):
  `projStoreAdd`, `projStoreAdd_apply`, `expect_projStoreAdd`, `projStoreAddLem_one`,
  `projStoreAddIter`, `projStoreAddLem_many`, `projStoreAddZero`, `seqPolya`,
  `lipschitzWith_projStoreAddZero`, `projStoreAddZero_eq_pure_prodWithLp`,
  `dist_projStoreAddZero`, `lipschitzWith_seqPolya`,
  `map_acc_seqPolya`, `projStoreAddLem_iter`, `polya_eq_kleisliComp`.
- `\label{PolyaIsomThm}` (L4249–4310): `lipschitzWith_polya`, `polyaIsomThm`, `dist_polya`,
  `wassersteinDist_polya`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_18182

public section

open OptimalTransport
open scoped BigOperators NNReal

/-! ### Multichoose identities and Pólya distribution -/

/-- First multichoose absorption identity: $(n + m) \cdot \left(\!\binom{n}{m}\!\right) =
(m + 1) \cdot \left(\!\binom{n}{m + 1}\!\right)$ for all $n, m \in \mathbb{N}$. -/
theorem add_mul_multichoose (n m : ℕ) :
    (n + m) * n.multichoose m = (m + 1) * n.multichoose (m + 1) := by
  cases n with
  | zero => cases m <;> simp
  | succ c =>
    rw [Nat.multichoose_eq, Nat.multichoose_eq, show c + 1 + m - 1 = c + m by omega,
      show c + 1 + (m + 1) - 1 = c + m + 1 by omega, show c + 1 + m = c + m + 1 by omega,
      Nat.add_one_mul_choose_eq, mul_comm]

/-- Second multichoose absorption identity: $\left(\!\binom{n}{m + 1}\!\right) \cdot (m + 1) =
n \cdot \left(\!\binom{n + 1}{m}\!\right)$ for all $n, m \in \mathbb{N}$. -/
theorem multichoose_succ_mul (n m : ℕ) :
    n.multichoose (m + 1) * (m + 1) = n * (n + 1).multichoose m := by
  cases n with
  | zero => simp
  | succ c =>
    rw [Nat.multichoose_eq, Nat.multichoose_eq, show c + 1 + (m + 1) - 1 = c + 1 + m by omega,
      show c + 1 + 1 + m - 1 = c + 1 + m by omega, Nat.choose_succ_right_eq,
      show c + 1 + m - m = c + 1 by omega, mul_comm]

/-- Strict positivity $0 < \left(\!\binom{L}{K}\!\right)$ for every $L > 0$ and
$K \in \mathbb{N}$. -/
theorem multichoose_pos {L : ℕ} [NeZero L] (K : ℕ) : 0 < L.multichoose K := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [Nat.multichoose_eq, show c + 1 + K - 1 = c + K by omega]
  exact Nat.choose_pos (Nat.le_add_left K c)

private lemma prod_multichoose_cons {K L : ℕ} {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) {z : X} (hz : z ∈ υ.supp) :
    (υ.count z + φ.count z) * ∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) =
      (KantorovichSym.cons z φ).count z *
        ∏ x ∈ υ.supp, (υ.count x).multichoose ((KantorovichSym.cons z φ).count x) := by
  classical
  rw [← Finset.mul_prod_erase υ.supp _ hz, ← mul_assoc, add_mul_multichoose]
  have hcz : (KantorovichSym.cons z φ).count z = φ.count z + 1 := by simp
  have hrest :
      ∏ x ∈ υ.supp.erase z, (υ.count x).multichoose (φ.count x) =
        ∏ x ∈ υ.supp.erase z,
          (υ.count x).multichoose ((KantorovichSym.cons z φ).count x) :=
    Finset.prod_congr rfl fun x hx ↦ by
      have hne : x ≠ z := Finset.ne_of_mem_erase hx
      simp [hne]
  rw [← hcz, hrest, mul_assoc,
    Finset.mul_prod_erase υ.supp
      (fun x ↦ (υ.count x).multichoose ((KantorovichSym.cons z φ).count x)) hz]

private lemma supp_erase_subset {K : ℕ} {X : Type*} {ψ : KantorovichSym (K + 1) X}
    {z : X} (hz : z ∈ ψ.supp) {s : Finset X} (hψ : ψ.supp ⊆ s) :
    (ψ.erase z hz).supp ⊆ s := by
  classical
  intro w hw
  have hpos : 0 < (ψ.erase z hz).count w := (KantorovichSym.mem_supp_iff _ _).1 hw
  rw [KantorovichSym.count_erase] at hpos
  exact hψ ((KantorovichSym.mem_supp_iff _ _).2 (by omega))

private lemma sum_add_count_mul_prod_multichoose {K L : ℕ} {X : Type*} [DecidableEq X]
    (υ : KantorovichSym L X) (g : KantorovichSym (K + 1) X → ℝ) :
    ∑ φ ∈ KantorovichSym.finsetSym K υ.supp, ∑ z ∈ υ.supp,
      (((υ.count z + φ.count z) *
        ∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) *
        g (KantorovichSym.cons z φ) =
    ((K + 1 : ℕ) : ℝ) * ∑ ψ ∈ KantorovichSym.finsetSym (K + 1) υ.supp,
      ((∏ x ∈ υ.supp, (υ.count x).multichoose (ψ.count x) : ℕ) : ℝ) * g ψ := by
  rw [Finset.sum_comm]
  have hinner : ∀ z ∈ υ.supp,
      ∑ φ ∈ KantorovichSym.finsetSym K υ.supp,
        (((υ.count z + φ.count z) *
          ∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) *
          g (KantorovichSym.cons z φ) =
      ∑ ψ ∈ KantorovichSym.finsetSym (K + 1) υ.supp,
        (ψ.count z : ℝ) *
          (((∏ x ∈ υ.supp, (υ.count x).multichoose (ψ.count x) : ℕ) : ℝ) * g ψ) := fun z hz ↦ by
    calc ∑ φ ∈ KantorovichSym.finsetSym K υ.supp,
          (((υ.count z + φ.count z) *
            ∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) *
            g (KantorovichSym.cons z φ)
        = ∑ φ ∈ KantorovichSym.finsetSym K υ.supp,
            ((KantorovichSym.cons z φ).count z : ℝ) *
              (((∏ x ∈ υ.supp,
                (υ.count x).multichoose ((KantorovichSym.cons z φ).count x) : ℕ) : ℝ) *
                g (KantorovichSym.cons z φ)) :=
          Finset.sum_congr rfl fun φ _ ↦ by
            rw [prod_multichoose_cons υ φ hz, Nat.cast_mul, mul_assoc]
      _ = ∑ ψ ∈ (KantorovichSym.finsetSym (K + 1) υ.supp).filter (fun ψ ↦ z ∈ ψ.supp),
            (ψ.count z : ℝ) *
              (((∏ x ∈ υ.supp, (υ.count x).multichoose (ψ.count x) : ℕ) : ℝ) * g ψ) := by
          refine Finset.sum_bij (fun φ _ ↦ KantorovichSym.cons z φ) ?_ ?_ ?_ ?_
          · intro φ hφ
            rw [Finset.mem_filter, KantorovichSym.mem_finsetSym_iff, KantorovichSym.supp_cons]
            exact ⟨Finset.insert_subset hz (KantorovichSym.mem_finsetSym_iff.1 hφ),
              Finset.mem_insert_self z φ.supp⟩
          · intro φ₁ _ φ₂ _ h
            exact (KantorovichSym.erase_cons z φ₁).symm.trans ((by simp_rw [h] :
              (KantorovichSym.cons z φ₁).erase z (KantorovichSym.mem_supp_cons_self z φ₁) =
                (KantorovichSym.cons z φ₂).erase z
                  (KantorovichSym.mem_supp_cons_self z φ₂)).trans
              (KantorovichSym.erase_cons z φ₂))
          · intro ψ hψ
            rcases Finset.mem_filter.1 hψ with ⟨hψs, hzψ⟩
            exact ⟨ψ.erase z hzψ, KantorovichSym.mem_finsetSym_iff.2
              (supp_erase_subset hzψ (KantorovichSym.mem_finsetSym_iff.1 hψs)),
              KantorovichSym.cons_erase ψ z hzψ⟩
          · intro _ _; rfl
      _ = ∑ ψ ∈ KantorovichSym.finsetSym (K + 1) υ.supp,
            (ψ.count z : ℝ) *
              (((∏ x ∈ υ.supp, (υ.count x).multichoose (ψ.count x) : ℕ) : ℝ) * g ψ) :=
          Finset.sum_subset
            (Finset.filter_subset (fun ψ : KantorovichSym (K + 1) X ↦ z ∈ ψ.supp) _)
            fun ψ hψs hnot ↦ by
              have hz0 : ψ.count z = 0 :=
                (ψ.notMem_supp_iff z).1 fun hzψ ↦ hnot (Finset.mem_filter.2 ⟨hψs, hzψ⟩)
              simp [hz0]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum,
    ψ.sum_count_of_supp_subset (KantorovichSym.mem_finsetSym_iff.1 hψ)]

/-- Multiset Vandermonde identity for multichoose coefficients: summing
$\prod_{x \in \mathrm{supp}(\upsilon)} \left(\!\binom{\upsilon(x)}{\varphi(x)}\!\right)$ over all
$\varphi \in \mathcal{M}[K](\mathrm{supp}(\upsilon))$ yields $\left(\!\binom{L}{K}\!\right)$. -/
theorem sum_prod_multichoose_eq {L : ℕ} {X : Type*} [DecidableEq X]
    (υ : KantorovichSym L X) (K : ℕ) :
    ∑ φ ∈ KantorovichSym.finsetSym K υ.supp,
      ∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) = L.multichoose K := by
  induction K with
  | zero =>
    have h0 : KantorovichSym.finsetSym 0 υ.supp = {default} := by
      ext φ; rw [KantorovichSym.mem_finsetSym_iff, Finset.mem_singleton, Unique.eq_default φ]; simp
    rw [h0, Finset.sum_singleton]; simp
  | succ K ih =>
    have hstep := sum_add_count_mul_prod_multichoose (K := K) υ (fun _ ↦ 1)
    simp only [mul_one] at hstep
    have hlhs :
        ∑ φ ∈ KantorovichSym.finsetSym K υ.supp, ∑ z ∈ υ.supp,
          (((υ.count z + φ.count z) *
            ∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) =
        ((L + K : ℕ) : ℝ) * (L.multichoose K : ℝ) := by
      rw [← ih, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      push_cast; rw [← Finset.sum_mul]; congr 1
      rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, υ.sum_count_supp,
        φ.sum_count_of_supp_subset (KantorovichSym.mem_finsetSym_iff.1 hφ)]
    rw [hlhs, ← Nat.cast_sum] at hstep
    have hnat : (L + K) * L.multichoose K =
        (K + 1) * ∑ ψ ∈ KantorovichSym.finsetSym (K + 1) υ.supp,
          ∏ x ∈ υ.supp, (υ.count x).multichoose (ψ.count x) := by exact_mod_cast hstep
    rw [add_mul_multichoose] at hnat
    exact (Nat.mul_left_cancel (Nat.succ_pos K) hnat).symm

private lemma prod_multichoose_pos {K L : ℕ} {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) :
    0 < ∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) :=
  Finset.prod_pos fun x hx ↦
    let ⟨hx0⟩ : NeZero (υ.count x) := ⟨((υ.mem_supp_iff x).1 hx).ne'⟩
    @multichoose_pos (υ.count x) ⟨hx0⟩ (φ.count x)

private noncomputable def polyaWeight (K : ℕ) {L : ℕ} {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) : ℝ :=
  @ite ℝ (φ.supp ⊆ υ.supp) (Classical.propDecidable _)
    (((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) / (L.multichoose K : ℝ)) 0

private lemma polyaWeight_mem_finsetSym {K L : ℕ} {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) (h : polyaWeight K υ φ ≠ 0) :
    φ ∈ @KantorovichSym.finsetSym X (Classical.decEq X) K υ.supp := by
  rw [@KantorovichSym.mem_finsetSym_iff X (Classical.decEq X)]
  by_contra hsub
  exact h (by simp [polyaWeight, hsub])

/-- Pólya drawing distribution $\mathrm{polya}[K](\upsilon)$ of draw size $K$ from a nonempty urn
$\upsilon : \mathrm{KantorovichSym}\,L\,X$ ($L > 0$), assigning weight
$\prod_{x \in \mathrm{supp}(\upsilon)} \left(\!\binom{\upsilon(x)}{\varphi(x)}\!\right) /
\left(\!\binom{L}{K}\!\right)$ to multisets $\varphi$ supported in $\mathrm{supp}(\upsilon)$. -/
noncomputable def polya (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) : FiniteProbMeasure (KantorovichSym K X) where
  toFun := Finsupp.onFinset (@KantorovichSym.finsetSym X (Classical.decEq X) K υ.supp)
    (polyaWeight K υ) (polyaWeight_mem_finsetSym υ)
  nonneg φ := by
    rw [Finsupp.onFinset_apply]; unfold polyaWeight; split_ifs <;> positivity
  sum_eq_one := by
    rw [Finsupp.onFinset_sum _ (fun _ ↦ rfl)]
    have hcongr :
        ∑ φ ∈ @KantorovichSym.finsetSym X (Classical.decEq X) K υ.supp, polyaWeight K υ φ =
          ∑ φ ∈ @KantorovichSym.finsetSym X (Classical.decEq X) K υ.supp,
            ((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) /
              (L.multichoose K : ℝ) :=
      Finset.sum_congr rfl fun φ hφ ↦ by
        have hsub := (@KantorovichSym.mem_finsetSym_iff X (Classical.decEq X)).1 hφ
        simp [polyaWeight, hsub]
    rw [hcongr, ← Finset.sum_div, ← Nat.cast_sum,
      @sum_prod_multichoose_eq L X (Classical.decEq X) υ K,
      div_self (Nat.cast_ne_zero.2 (multichoose_pos (L := L) K).ne')]

/-- Pointwise evaluation of `polya K υ` on any multiset supported in `υ.supp`. -/
theorem polya_apply_of_supp_subset {K L : ℕ} [NeZero L] {X : Type*}
    {υ : KantorovichSym L X} {φ : KantorovichSym K X} (h : φ.supp ⊆ υ.supp) :
    (polya K υ).toFun φ =
      ((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) / (L.multichoose K : ℝ) :=
  (Finsupp.onFinset_apply (hf := polyaWeight_mem_finsetSym υ)).trans (by simp [polyaWeight, h])

/-- Pointwise evaluation of `polya K υ` outside `υ.supp` is $0$. -/
theorem polya_apply_of_not_supp_subset {K L : ℕ} [NeZero L] {X : Type*}
    {υ : KantorovichSym L X} {φ : KantorovichSym K X} (h : ¬ φ.supp ⊆ υ.supp) :
    (polya K υ).toFun φ = 0 :=
  (Finsupp.onFinset_apply (hf := polyaWeight_mem_finsetSym υ)).trans (by simp [polyaWeight, h])

/-- Pointwise evaluation formula for `polya K υ` at $\varphi : \mathrm{KantorovichSym}\,K\,X$. -/
@[simp, grind =]
theorem polya_apply (K : ℕ) {L : ℕ} [NeZero L] {X : Type*} [DecidableEq X]
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) :
    (polya K υ).toFun φ =
      if φ.supp ⊆ υ.supp then
        ((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) / (L.multichoose K : ℝ)
      else 0 := by
  split_ifs with h
  · exact polya_apply_of_supp_subset h
  · exact polya_apply_of_not_supp_subset h

/-- Support membership for `polya K υ`: $\varphi \in \mathrm{supp}(\mathrm{polya}[K](\upsilon))$
if and only if $\mathrm{supp}(\varphi) \subseteq \mathrm{supp}(\upsilon)$. -/
@[grind =]
theorem mem_supp_polya_iff {K L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) :
    φ ∈ (polya K υ).support ↔ φ.supp ⊆ υ.supp := by
  rw [FiniteProbMeasure.mem_support_iff]
  by_cases h : φ.supp ⊆ υ.supp
  · rw [polya_apply_of_supp_subset h]
    exact iff_of_true
      (div_pos (Nat.cast_pos.2 (prod_multichoose_pos υ φ))
        (Nat.cast_pos.2 (multichoose_pos K))).ne' h
  · rw [polya_apply_of_not_supp_subset h]
    exact iff_of_false (by simp) h

/-- Support of `polya K υ` as `KantorovichSym.finsetSym K υ.supp`. -/
@[simp]
theorem supp_polya (K : ℕ) {L : ℕ} [NeZero L] {X : Type*} [DecidableEq X]
    (υ : KantorovichSym L X) :
    (polya K υ).support = KantorovichSym.finsetSym K υ.supp := by
  ext φ; rw [mem_supp_polya_iff, KantorovichSym.mem_finsetSym_iff]

private lemma finiteProbMeasure_eq_of_unique {α : Type*} [Unique α]
    (μ ν : FiniteProbMeasure α) : μ = ν := by
  refine FiniteProbMeasure.ext_toFun fun a ↦ ?_
  obtain rfl := Unique.eq_default a
  have hsub : ∀ ω : FiniteProbMeasure α, ω.support ⊆ ({default} : Finset α) :=
    fun _ b _ ↦ Finset.mem_singleton.2 (Unique.eq_default b)
  have h1 := μ.sum_eq_one_of_support_subset (hsub μ)
  have h2 := ν.sum_eq_one_of_support_subset (hsub ν)
  rw [Finset.sum_singleton] at h1 h2
  exact h1.trans h2.symm

/-- At draw size $K = 0$, `polya 0 υ` is the Dirac mass at the unique empty multiset `default`. -/
@[simp]
theorem polya_zero {L : ℕ} [NeZero L] {X : Type*} (υ : KantorovichSym L X) :
    polya 0 υ = FiniteProbMeasure.dirac default :=
  finiteProbMeasure_eq_of_unique _ _

/-! ### Frequentist learning after Pólya drawing -/

private lemma prod_multichoose_mul_count_cons {m L : ℕ} {X : Type*}
    (υ : KantorovichSym L X) (φ' : KantorovichSym m X) {y : X} (hy : y ∈ υ.supp) :
    (∏ x ∈ υ.supp, (υ.count x).multichoose ((KantorovichSym.cons y φ').count x)) *
        (KantorovichSym.cons y φ').count y =
      υ.count y *
        ∏ x ∈ (KantorovichSym.cons y υ).supp,
          ((KantorovichSym.cons y υ).count x).multichoose (φ'.count x) := by
  classical
  have hsupp : (KantorovichSym.cons y υ).supp = υ.supp := by
    rw [KantorovichSym.supp_cons, Finset.insert_eq_of_mem hy]
  rw [hsupp, ← Finset.mul_prod_erase υ.supp _ hy, mul_right_comm,
    ← Finset.mul_prod_erase υ.supp
      (fun x ↦ ((KantorovichSym.cons y υ).count x).multichoose (φ'.count x)) hy]
  have hrest :
      ∏ x ∈ υ.supp.erase y,
        (υ.count x).multichoose ((KantorovichSym.cons y φ').count x) =
      ∏ x ∈ υ.supp.erase y,
        ((KantorovichSym.cons y υ).count x).multichoose (φ'.count x) :=
    Finset.prod_congr rfl fun x hx ↦ by
      have hne : x ≠ y := Finset.ne_of_mem_erase hx
      simp [hne]
  rw [hrest, show (KantorovichSym.cons y φ').count y = φ'.count y + 1 by simp,
    show (KantorovichSym.cons y υ).count y = υ.count y + 1 by simp, ← mul_assoc,
    multichoose_succ_mul]

/-- Pushing `polya K υ` forward along Kleisli frequentist learning `flrn` recovers `flrn υ` for
every nonempty urn $\upsilon : \mathrm{KantorovichSym}\,L\,X$ ($L > 0$) and positive draw size
$K > 0$. -/
theorem polyaFlrnProp {K L : ℕ} [NeZero K] [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) :
    (polya K υ).bind flrn = flrn υ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne K)
  ext y
  rw [FiniteProbMeasure.bind_apply, supp_polya]
  by_cases hy : y ∈ υ.supp
  · have hsupp_cons : (KantorovichSym.cons y υ).supp = υ.supp := by
      rw [KantorovichSym.supp_cons, Finset.insert_eq_of_mem hy]
    calc ∑ φ ∈ KantorovichSym.finsetSym (m + 1) υ.supp,
          (polya (m + 1) υ).toFun φ * (flrn φ).toFun y
        = ∑ φ ∈ (KantorovichSym.finsetSym (m + 1) υ.supp).filter (fun φ ↦ y ∈ φ.supp),
            (((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x)) * φ.count y : ℕ) : ℝ) /
              ((L.multichoose (m + 1) * (m + 1) : ℕ) : ℝ) := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun φ ↦ y ∈ φ.supp) _)]
          · refine Finset.sum_congr rfl fun φ hφ ↦ ?_
            have hsub := KantorovichSym.mem_finsetSym_iff.1 (Finset.mem_filter.1 hφ).1
            rw [polya_apply_of_supp_subset hsub, flrn_apply, div_mul_div_comm]; push_cast; rfl
          · intro φ hφs hnot
            have hy0 : φ.count y = 0 :=
              (φ.notMem_supp_iff y).1 fun hyφ ↦ hnot (Finset.mem_filter.2 ⟨hφs, hyφ⟩)
            simp [flrn_apply, hy0]
      _ = ∑ φ' ∈ KantorovichSym.finsetSym m (KantorovichSym.cons y υ).supp,
            (flrn υ).toFun y * (polya m (KantorovichSym.cons y υ)).toFun φ' := by
          refine Finset.sum_bij (fun φ hφ ↦ φ.erase y (Finset.mem_filter.1 hφ).2) ?_ ?_ ?_ ?_
          · intro φ hφ
            rcases Finset.mem_filter.1 hφ with ⟨hφs, hyφ⟩
            rw [KantorovichSym.mem_finsetSym_iff, hsupp_cons]
            exact supp_erase_subset hyφ (KantorovichSym.mem_finsetSym_iff.1 hφs)
          · intro φ₁ hφ₁ φ₂ hφ₂ h
            exact (KantorovichSym.cons_erase φ₁ y (Finset.mem_filter.1 hφ₁).2).symm.trans
              ((congrArg (KantorovichSym.cons y) h).trans
                (KantorovichSym.cons_erase φ₂ y (Finset.mem_filter.1 hφ₂).2))
          · intro φ' hφ'
            have hsub' : φ'.supp ⊆ υ.supp := by
              rw [← hsupp_cons]; exact KantorovichSym.mem_finsetSym_iff.1 hφ'
            refine ⟨KantorovichSym.cons y φ', ?_, KantorovichSym.erase_cons y φ'⟩
            rw [Finset.mem_filter, KantorovichSym.mem_finsetSym_iff, KantorovichSym.supp_cons]
            exact ⟨Finset.insert_subset hy hsub', Finset.mem_insert_self y φ'.supp⟩
          · intro φ hφ
            let φ' := φ.erase y (Finset.mem_filter.1 hφ).2
            change _ = (flrn υ).toFun y * (polya m (KantorovichSym.cons y υ)).toFun φ'
            have hcons : φ = KantorovichSym.cons y φ' :=
              (KantorovichSym.cons_erase φ y (Finset.mem_filter.1 hφ).2).symm
            have hsub' : φ'.supp ⊆ (KantorovichSym.cons y υ).supp := by
              rw [hsupp_cons]
              exact supp_erase_subset _ (KantorovichSym.mem_finsetSym_iff.1
                (Finset.mem_filter.1 hφ).1)
            have hnum : (∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x)) * φ.count y =
                υ.count y * ∏ x ∈ (KantorovichSym.cons y υ).supp,
                  ((KantorovichSym.cons y υ).count x).multichoose (φ'.count x) := by
              rw [hcons, prod_multichoose_mul_count_cons υ φ' hy]
            rw [hnum, multichoose_succ_mul L m, flrn_apply, polya_apply_of_supp_subset hsub',
              div_mul_div_comm]
            push_cast; rfl
      _ = (flrn υ).toFun y := by
          rw [← Finset.mul_sum, ← supp_polya,
            (polya m (KantorovichSym.cons y υ)).sum_support_eq_one, mul_one]
  · have hy0 : υ.count y = 0 := (υ.notMem_supp_iff y).1 hy
    rw [Finset.sum_eq_zero]
    · simp [flrn_apply, hy0]
    · intro φ hφ
      have hsub := KantorovichSym.mem_finsetSym_iff.1 hφ
      have hφy : φ.count y = 0 := (φ.notMem_supp_iff y).1 fun hyφ ↦ hy (hsub hyφ)
      simp [flrn_apply, hφy]

/-! ### Projection-store-add channel, Kleisli iteration, and sequence Pólya -/

private def projStoreAddStep {L N : ℕ} {X : Type*}
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X)))
    (ij : Fin (L + N) × Fin (N + 1)) :
    WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin (N + 1) ↦ X)) :=
  WithLp.toLp 1 (p.fst, WithLp.toLp 1 (Fin.insertNth ij.2 (Fin.append p.fst p.snd ij.1) p.snd))

private lemma toLp_fst {A B : Type*} (a : A) (b : B) : (WithLp.toLp 1 (a, b)).fst = a := rfl
private lemma toLp_snd {A B : Type*} (a : A) (b : B) : (WithLp.toLp 1 (a, b)).snd = b := rfl

/-- The `projection-store-add` Markov channel $\mathrm{proj\text{-}store\text{-}add} :
X^L \times X^N \to \mathrm{FiniteProbMeasure}(X^L \times X^{N + 1})$ ($L > 0$), drawing an index
$i \in \mathrm{Fin}\,(L + N)$ from the concatenation $\vec{x} \mathbin{+\!\!+} \vec{y}$ and an
insertion slot $j \in \mathrm{Fin}\,(N + 1)$ uniformly at random, keeping $\vec{x}$ intact and
inserting $(\vec{x} \mathbin{+\!\!+} \vec{y})_i$ into $\vec{y}$ at position $j$. -/
noncomputable def projStoreAdd {L N : ℕ} [NeZero L] {X : Type*}
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X))) :
    FiniteProbMeasure
      (WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin (N + 1) ↦ X))) :=
  (FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset (Fin (L + N) × Fin (N + 1)))
    (@Finset.univ_nonempty (Fin (L + N) × Fin (N + 1)) _
      ⟨(⟨0, Nat.add_pos_left (NeZero.pos L) N⟩, 0)⟩)).map
    (fun ij ↦ WithLp.toLp 1
      (p.fst, WithLp.toLp 1 (Fin.insertNth ij.2 (Fin.append p.fst p.snd ij.1) p.snd)))

/-- Unfolding formula for `projStoreAdd`. -/
lemma projStoreAdd_def {L N : ℕ} [NeZero L] {X : Type*}
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X))) :
    projStoreAdd p =
      (FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset (Fin (L + N) × Fin (N + 1)))
        (@Finset.univ_nonempty (Fin (L + N) × Fin (N + 1)) _
          ⟨(⟨0, Nat.add_pos_left (NeZero.pos L) N⟩, 0)⟩)).map
        (fun ij ↦ WithLp.toLp 1
          (p.fst, WithLp.toLp 1 (Fin.insertNth ij.2 (Fin.append p.fst p.snd ij.1) p.snd))) := by
  rfl

/-- Pointwise evaluation of `projStoreAdd p` at $q \in X^L \times X^{N + 1}$. -/
@[simp, grind =]
theorem projStoreAdd_apply {L N : ℕ} [NeZero L] {X : Type*} [DecidableEq X]
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X)))
    (q : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin (N + 1) ↦ X))) :
    (projStoreAdd p).toFun q =
      ((Finset.univ.filter (fun ij : Fin (L + N) × Fin (N + 1) ↦
        WithLp.toLp 1
          (p.fst, WithLp.toLp 1 (Fin.insertNth ij.2 (Fin.append p.fst p.snd ij.1) p.snd)) =
            q)).card : ℝ) / (((L + N) * (N + 1) : ℕ) : ℝ) := by
  let hne := @Finset.univ_nonempty (Fin (L + N) × Fin (N + 1)) _
    ⟨(⟨0, Nat.add_pos_left (NeZero.pos L) N⟩, 0)⟩
  rw [projStoreAdd_def, FiniteProbMeasure.map_apply, FiniteProbMeasure.support_uniformOfFinset]
  have hcard : ((Finset.univ : Finset (Fin (L + N) × Fin (N + 1))).card : ℝ) =
      (((L + N) * (N + 1) : ℕ) : ℝ) := by simp
  have hcongr :
      (∑ ij ∈ Finset.univ.filter
          (fun ij : Fin (L + N) × Fin (N + 1) ↦ projStoreAddStep p ij = q),
        (FiniteProbMeasure.uniformOfFinset Finset.univ hne).toFun ij) =
      ∑ _ij ∈ Finset.univ.filter
          (fun ij : Fin (L + N) × Fin (N + 1) ↦ projStoreAddStep p ij = q),
        ((((L + N) * (N + 1) : ℕ) : ℝ))⁻¹ :=
    Finset.sum_congr rfl fun ij _ ↦ by
      rw [FiniteProbMeasure.uniformOfFinset_apply_of_mem hne (Finset.mem_univ ij), hcard]
  change (∑ ij ∈ Finset.univ.filter (fun ij ↦ projStoreAddStep p ij = q),
    (FiniteProbMeasure.uniformOfFinset Finset.univ hne).toFun ij) = _
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; rfl

/-- Expectation under `projStoreAdd p` averages uniformly with weight
$\frac{1}{(L + N)(N + 1)}$ over all
$(i, j) \in \mathrm{Fin}\,(L + N) \times \mathrm{Fin}\,(N + 1)$. -/
theorem expect_projStoreAdd {L N : ℕ} [NeZero L] {X : Type*}
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X)))
    (f : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin (N + 1) ↦ X)) → ℝ) :
    (projStoreAdd p).integral f =
      (∑ i : Fin (L + N), ∑ j : Fin (N + 1),
        f (WithLp.toLp 1
          (p.fst, WithLp.toLp 1 (Fin.insertNth j (Fin.append p.fst p.snd i) p.snd)))) /
        (((L + N) * (N + 1) : ℕ) : ℝ) := by
  rw [projStoreAdd_def, FiniteProbMeasure.integral_map,
    FiniteProbMeasure.integral_uniformOfFinset]
  have hcard : ((Finset.univ : Finset (Fin (L + N) × Fin (N + 1))).card : ℝ) =
      (((L + N) * (N + 1) : ℕ) : ℝ) := by simp
  rw [hcard, ← Fintype.sum_prod_type']; rfl

private lemma sum_uniform_weights_prod {L N : ℕ} [NeZero L] :
    ∑ _ij ∈ (Finset.univ : Finset (Fin (L + N) × Fin (N + 1))),
      (1 : ℝ) / (((L + N) * (N + 1) : ℕ) : ℝ) = 1 := by
  have hLN : L + N ≠ 0 := by have := NeZero.ne L; omega
  have hpos : (((L + N) * (N + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero hLN (Nat.succ_ne_zero N))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div, Nat.cast_mul, ← Nat.cast_mul, div_self hpos]

private lemma projStoreAdd_eq_finsetConvexComb_step {L N : ℕ} [NeZero L] {X : Type*}
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X))) :
    projStoreAdd p =
      FiniteProbMeasure.finsetConvexComb
        (Finset.univ : Finset (Fin (L + N) × Fin (N + 1)))
        (fun _ ↦ (1 : ℝ) / (((L + N) * (N + 1) : ℕ) : ℝ))
        (fun ij ↦ FiniteProbMeasure.dirac (projStoreAddStep p ij))
        (fun _ _ ↦ by positivity)
        sum_uniform_weights_prod := by
  classical
  ext q
  rw [projStoreAdd_apply, FiniteProbMeasure.finsetConvexComb_apply, ← Finset.mul_sum]
  have hsum :
      (∑ x : Fin (L + N) × Fin (N + 1),
        (FiniteProbMeasure.dirac (projStoreAddStep p x)).toFun q) =
      ((Finset.univ.filter (fun ij : Fin (L + N) × Fin (N + 1) ↦
        projStoreAddStep p ij = q)).card : ℝ) := by
    simp only [FiniteProbMeasure.dirac_apply, Finset.sum_boole]
  rw [hsum, one_div_mul_eq_div]; rfl

private lemma withLp_dist_eq {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (p q : WithLp 1 (A × B)) : dist p q = dist p.fst q.fst + dist p.snd q.snd := by
  rw [WithLp.prod_dist_eq_add (by simp)]; simp

private lemma piLp_dist_eq {n : ℕ} {A : Type*} [PseudoMetricSpace A]
    (x y : PiLp 1 (fun _ : Fin n ↦ A)) : dist x y = ∑ i : Fin n, dist (x i) (y i) := by
  rw [PiLp.dist_eq_sum (by simp)]; simp

private lemma dist_insertNth {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (j : Fin (N + 1)) (z z' : X) (y y' : PiLp 1 (fun _ : Fin N ↦ X)) :
    dist (WithLp.toLp 1 (Fin.insertNth j z y) : PiLp 1 (fun _ : Fin (N + 1) ↦ X))
        (WithLp.toLp 1 (Fin.insertNth j z' y')) =
      dist z z' + dist y y' := by
  rw [piLp_dist_eq, piLp_dist_eq]
  change (∑ i : Fin (N + 1),
    dist (@Fin.insertNth N (fun _ ↦ X) j z y i) (@Fin.insertNth N (fun _ ↦ X) j z' y' i)) = _
  rw [Fin.sum_univ_succAbove _ j]
  simp

/-- The channel `projStoreAdd` on $X^L \times X^N$ ($L > 0$) has Lipschitz constant
$\frac{L + N + 1}{L + N}$. -/
theorem projStoreAddLem_one {L N : ℕ} [NeZero L] {X : Type*} [MetricSpace X] :
    LipschitzWith (((L + N + 1 : ℕ) : ℝ≥0) / ((L + N : ℕ) : ℝ≥0))
      (projStoreAdd (L := L) (N := N) (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  have hLN : ((L + N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := NeZero.ne L; omega)
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
  rw [projStoreAdd_eq_finsetConvexComb_step p, projStoreAdd_eq_finsetConvexComb_step q]
  refine (FiniteProbMeasure.dist_finsetConvexComb_le _ _ _ _ _ _).trans_eq ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hstep : ∀ (i : Fin (L + N)) (j : Fin (N + 1)),
      dist (FiniteProbMeasure.dirac (projStoreAddStep p (i, j)))
        (FiniteProbMeasure.dirac (projStoreAddStep q (i, j))) =
      dist p q + dist (Fin.append p.fst p.snd i) (Fin.append q.fst q.snd i) := fun i j ↦ by
    rw [FiniteProbMeasure.isometry_dirac.dist_eq, projStoreAddStep, projStoreAddStep,
      withLp_dist_eq]
    change dist p.fst q.fst +
      dist (WithLp.toLp 1 (Fin.insertNth j (Fin.append p.fst p.snd i) p.snd) :
        PiLp 1 (fun _ : Fin (N + 1) ↦ X))
        (WithLp.toLp 1 (Fin.insertNth j (Fin.append q.fst q.snd i) q.snd)) = _
    rw [dist_insertNth, withLp_dist_eq p q]
    ring
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have happ : (∑ i : Fin (L + N), dist (Fin.append p.fst p.snd i) (Fin.append q.fst q.snd i)) =
      dist p q := by
    rw [Fin.sum_univ_add, withLp_dist_eq p q, piLp_dist_eq, piLp_dist_eq]; simp
  rw [happ]
  push_cast; field_simp

/-- The $K$-fold Kleisli iteration $\mathrm{proj\text{-}store\text{-}add}^K :
X^L \times X^N \to \mathrm{FiniteProbMeasure}(X^L \times X^{N + K})$ ($L > 0$). -/
noncomputable def projStoreAddIter : ∀ (K : ℕ) {L N : ℕ} [NeZero L] {X : Type*},
    WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X)) →
      FiniteProbMeasure
        (WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin (N + K) ↦ X)))
  | 0, _, _, _, _, p => FiniteProbMeasure.dirac p
  | K + 1, _, _, _, _, p => (projStoreAddIter K p).bind projStoreAdd

/-- Zero-step Kleisli iteration `projStoreAddIter 0` is `FiniteProbMeasure.dirac`. -/
@[simp]
theorem projStoreAddIter_zero {L N : ℕ} [NeZero L] {X : Type*}
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X))) :
    projStoreAddIter 0 p = FiniteProbMeasure.dirac p := by rfl

/-- Step recursion `projStoreAddIter (K + 1) p = (projStoreAddIter K p).bind projStoreAdd`. -/
@[simp]
theorem projStoreAddIter_succ (K : ℕ) {L N : ℕ} [NeZero L] {X : Type*}
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X))) :
    projStoreAddIter (K + 1) p = (projStoreAddIter K p).bind projStoreAdd := by rfl

/-- Single-step Kleisli iteration `projStoreAddIter 1` equals `projStoreAdd`. -/
theorem projStoreAddIter_one {L N : ℕ} [NeZero L] {X : Type*}
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin N ↦ X))) :
    projStoreAddIter 1 p = projStoreAdd p := by
  rw [projStoreAddIter_succ, projStoreAddIter_zero, FiniteProbMeasure.dirac_bind]

/-- The $K$-fold Kleisli iteration `projStoreAddIter K` on $X^L \times X^N$ ($L > 0$) has
Lipschitz constant $\frac{L + N + K}{L + N}$. -/
theorem projStoreAddLem_many (K : ℕ) {L N : ℕ} [NeZero L] {X : Type*} [MetricSpace X] :
    LipschitzWith (((L + N + K : ℕ) : ℝ≥0) / ((L + N : ℕ) : ℝ≥0))
      (projStoreAddIter K (L := L) (N := N) (X := X)) := by
  have hLN_ne : L + N ≠ 0 := by have := NeZero.ne L; omega
  induction K with
  | zero =>
    have hc : (((L + N + 0 : ℕ) : ℝ≥0) / ((L + N : ℕ) : ℝ≥0)) = 1 :=
      div_self (Nat.cast_ne_zero.2 hLN_ne)
    rw [hc]
    exact FiniteProbMeasure.isometry_dirac.lipschitzWith
  | succ K ih =>
    have hcomp := FiniteProbMeasure.lipschitzWith_kleisliComp
      (projStoreAddLem_one (L := L) (N := N + K) (X := X)) ih
    have hfun :
        FiniteProbMeasure.kleisliComp
          (projStoreAddIter K (L := L) (N := N) (X := X)) projStoreAdd =
        projStoreAddIter (K + 1) (L := L) (N := N) (X := X) :=
      funext fun p ↦ by rw [FiniteProbMeasure.kleisliComp_apply, projStoreAddIter_succ]
    have hLNK_ne : ((L + N + K : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have htel :
        (((L + (N + K) + 1 : ℕ) : ℝ≥0) / ((L + (N + K) : ℕ) : ℝ≥0)) *
          (((L + N + K : ℕ) : ℝ≥0) / ((L + N : ℕ) : ℝ≥0)) =
        (((L + N + (K + 1) : ℕ) : ℝ≥0) / ((L + N : ℕ) : ℝ≥0)) := by
      rw [show L + (N + K) = L + N + K by omega, show L + N + K + 1 = L + N + (K + 1) by omega]
      exact div_mul_div_cancel₀ hLNK_ne
    rwa [htel, hfun] at hcomp

/-- Empty-store specialization $\mathrm{proj\text{-}store\text{-}add}^K(-, \langle\rangle) :
X^L \to \mathrm{FiniteProbMeasure}(X^L \times X^K)$ ($L > 0$). -/
noncomputable def projStoreAddZero : ∀ (K : ℕ) {L : ℕ} [NeZero L] {X : Type*},
    PiLp 1 (fun _ : Fin L ↦ X) →
      FiniteProbMeasure (WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin K ↦ X)))
  | 0, _, _, _, x => FiniteProbMeasure.dirac (WithLp.toLp 1 (x, WithLp.toLp 1 Fin.elim0))
  | K + 1, _, _, _, x => (projStoreAddZero K x).bind projStoreAdd

/-- At $K = 0$, `projStoreAddZero 0 x` is the Dirac mass at `(x, ⟨⟩)`. -/
@[simp]
theorem projStoreAddZero_zero {L : ℕ} [NeZero L] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) :
    projStoreAddZero 0 x =
      FiniteProbMeasure.dirac (WithLp.toLp 1 (x, WithLp.toLp 1 Fin.elim0)) := by rfl

/-- Step recursion `projStoreAddZero (K + 1) x = (projStoreAddZero K x).bind projStoreAdd`. -/
@[simp]
theorem projStoreAddZero_succ (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) :
    projStoreAddZero (K + 1) x = (projStoreAddZero K x).bind projStoreAdd := by rfl

private lemma finiteProbMeasure_ext_integral {A : Type*} {μ ν : FiniteProbMeasure A}
    (h : ∀ g : A → ℝ, μ.integral g = ν.integral g) : μ = ν := by
  classical
  ext a
  have eval_pt : ∀ ω : FiniteProbMeasure A,
      ω.integral (fun b ↦ if b = a then 1 else 0) = ω.toFun a := fun ω ↦ by
    rw [FiniteProbMeasure.integral_eq_sum_support]
    by_cases ha : a ∈ ω.support
    · rw [Finset.sum_eq_single_of_mem a ha (fun b _ hba ↦ by simp [hba])]; simp
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
        simp [hba]]
      exact ((ω.notMem_support_iff a).1 ha).symm
  rw [← eval_pt μ, ← eval_pt ν, h]

private def castSndPair {L M₁ M₂ : ℕ} {X : Type*} (h : M₁ = M₂)
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin M₁ ↦ X))) :
    WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin M₂ ↦ X)) :=
  WithLp.toLp 1 (p.fst, WithLp.toLp 1 (fun i : Fin M₂ ↦ p.snd (Fin.cast h.symm i)))

private lemma castSndPair_rfl {L M : ℕ} {X : Type*} :
    castSndPair (L := L) (X := X) (rfl : M = M) = id := by
  ext p : 1; rw [WithLp.ext_iff]; exact Prod.ext rfl (by ext i; rfl)

private lemma map_castSndPair_projStoreAdd {L M₁ M₂ : ℕ} [NeZero L] {X : Type*} (h : M₁ = M₂)
    (p : WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin M₁ ↦ X))) :
    (projStoreAdd p).map (castSndPair (congrArg (· + 1) h)) =
      projStoreAdd (castSndPair h p) := by
  subst h; rw [castSndPair_rfl, castSndPair_rfl, FiniteProbMeasure.map_id]; rfl

private lemma isometry_castSndPair {L M₁ M₂ : ℕ} {X : Type*} [PseudoMetricSpace X] (h : M₁ = M₂) :
    Isometry (castSndPair (L := L) (X := X) h) := by
  subst h; rw [castSndPair_rfl]; exact isometry_id

/-- Exact equivalence between `projStoreAddZero K x` and `projStoreAddIter K` evaluated at the
empty second sequence `(x, ⟨⟩) ∈ X^L × X^0` along the canonical reindexing `0 + K = K`. -/
theorem projStoreAddZero_eq_map_projStoreAddIter (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) :
    projStoreAddZero K x =
      (projStoreAddIter K (L := L) (N := 0)
        (WithLp.toLp 1 (x, WithLp.toLp 1 Fin.elim0))).map
        (fun p ↦ WithLp.toLp 1
          (p.fst, WithLp.toLp 1 (fun i : Fin K ↦ p.snd (Fin.cast (Nat.zero_add K).symm i)))) := by
  change projStoreAddZero K x =
     (projStoreAddIter K (L := L) (N := 0)
      (WithLp.toLp 1 (x, WithLp.toLp 1 Fin.elim0))).map (castSndPair (Nat.zero_add K))
  induction K with
  | zero =>
    rw [projStoreAddZero_zero, projStoreAddIter_zero, FiniteProbMeasure.map_dirac]; congr 1
  | succ K ih =>
    have hcast : Nat.zero_add (K + 1) = congrArg (· + 1) (Nat.zero_add K) :=
      Subsingleton.elim _ _
    rw [projStoreAddZero_succ, ih, FiniteProbMeasure.bind_map, projStoreAddIter_succ, hcast,
      FiniteProbMeasure.map_bind]
    congr 1; ext p : 1
    exact (map_castSndPair_projStoreAdd (Nat.zero_add K) p).symm

/-- Sequence Pólya channel $\mathrm{spol}[K] = (\cdot).\mathrm{map}\,\pi_2 \circ
\mathrm{projStoreAddZero}\,K : X^L \to \mathrm{FiniteProbMeasure}(X^K)$ ($L > 0$). -/
noncomputable def seqPolya (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) :=
  (projStoreAddZero K x).map WithLp.snd

/-- Unfolding formula for `seqPolya`. -/
lemma seqPolya_def (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) :
    seqPolya K x = (projStoreAddZero K x).map WithLp.snd := by rfl

/-- The empty-store iteration `projStoreAddZero K` ($L > 0$) has Lipschitz constant
$\frac{L + K}{L}$. -/
theorem lipschitzWith_projStoreAddZero (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    [MetricSpace X] :
    LipschitzWith (((L + K : ℕ) : ℝ≥0) / (L : ℝ≥0))
      (projStoreAddZero K (L := L) (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  have hiso := FiniteProbMeasure.isometry_map
    (isometry_castSndPair (L := L) (X := X) (Nat.zero_add K))
  rw [projStoreAddZero_eq_map_projStoreAddIter, projStoreAddZero_eq_map_projStoreAddIter]
  refine (hiso.dist_eq _ _).trans_le ?_
  have hmany := (projStoreAddLem_many K (L := L) (N := 0) (X := X)).dist_le_mul
    (WithLp.toLp 1 (x, WithLp.toLp 1 Fin.elim0))
    (WithLp.toLp 1 (x', WithLp.toLp 1 Fin.elim0))
  have hp0 :
      dist (WithLp.toLp 1 (x, WithLp.toLp 1 Fin.elim0) :
          WithLp 1 (PiLp 1 (fun _ : Fin L ↦ X) × PiLp 1 (fun _ : Fin 0 ↦ X)))
        (WithLp.toLp 1 (x', WithLp.toLp 1 Fin.elim0)) = dist x x' := by
    rw [withLp_dist_eq]; simp
  rw [hp0] at hmany
  simpa using hmany

private lemma fst_eq_of_mem_supp_projStoreAddZero (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) :
    ∀ p ∈ (projStoreAddZero K x).support, p.fst = x := by
  induction K with
  | zero =>
    intro p hp
    rw [projStoreAddZero_zero, FiniteProbMeasure.support_dirac, Finset.mem_singleton] at hp
    rw [hp]; rfl
  | succ K ih =>
    classical
    intro q hq
    rw [projStoreAddZero_succ, FiniteProbMeasure.mem_support_iff,
      FiniteProbMeasure.bind_apply] at hq
    obtain ⟨p, hp, hpq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    have hq_mem : q ∈ (projStoreAdd p).support :=
      (FiniteProbMeasure.mem_support_iff _ _).2 (right_ne_zero_of_mul hpq)
    rw [projStoreAdd_def, FiniteProbMeasure.support_map,
      FiniteProbMeasure.support_uniformOfFinset, Finset.mem_image] at hq_mem
    obtain ⟨ij, _, rfl⟩ := hq_mem
    exact ih p hp

/-- Tensor decomposition `projStoreAddZero K x = 1|x⟩ ⊗ seqPolya K x`: the first component of
`projStoreAddZero K x` factors out deterministically as `FiniteProbMeasure.dirac x`. -/
theorem projStoreAddZero_eq_pure_prodWithLp (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) :
    projStoreAddZero K x = (FiniteProbMeasure.dirac x).prodWithLp (seqPolya K x) := by
  classical
  ext q
  rw [FiniteProbMeasure.prodWithLp_apply, seqPolya_def]
  by_cases hq : q.fst = x
  · rw [hq, FiniteProbMeasure.dirac_apply_same, one_mul, FiniteProbMeasure.map_apply]
    by_cases hqm : q ∈ (projStoreAddZero K x).support
    · symm
      refine Finset.sum_eq_single_of_mem q (Finset.mem_filter.2 ⟨hqm, rfl⟩) fun p hp hpq ↦ ?_
      rcases Finset.mem_filter.1 hp with ⟨hpm, hpsnd⟩
      exfalso; apply hpq; rw [WithLp.ext_iff]
      exact Prod.ext ((fst_eq_of_mem_supp_projStoreAddZero K x p hpm).trans hq.symm) hpsnd
    · symm
      rw [Finset.sum_eq_zero]
      · exact (((projStoreAddZero K x).notMem_support_iff q).1 hqm).symm
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpm, hpsnd⟩
        exfalso; apply hqm
        have hpq : p = q := by
          rw [WithLp.ext_iff]
          exact Prod.ext ((fst_eq_of_mem_supp_projStoreAddZero K x p hpm).trans hq.symm) hpsnd
        exact hpq ▸ hpm
  · rw [FiniteProbMeasure.dirac_apply_of_ne (Ne.symm hq), zero_mul]
    exact ((projStoreAddZero K x).notMem_support_iff q).1 fun hqm ↦
      hq (fst_eq_of_mem_supp_projStoreAddZero K x q hqm)

/-- Isometric distance splitting $d(\mathrm{projStoreAddZero}\,K\,x,
\mathrm{projStoreAddZero}\,K\,x') = d(x, x') + d(\mathrm{seqPolya}\,K\,x,
\mathrm{seqPolya}\,K\,x')$. -/
theorem dist_projStoreAddZero (K : ℕ) {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X]
    (x x' : PiLp 1 (fun _ : Fin L ↦ X)) :
    dist (projStoreAddZero K x) (projStoreAddZero K x') =
      dist x x' + dist (seqPolya K x) (seqPolya K x') := by
  rw [projStoreAddZero_eq_pure_prodWithLp, projStoreAddZero_eq_pure_prodWithLp,
    FiniteProbMeasure.dist_prodWithLp, FiniteProbMeasure.dist_dirac_dirac]

/-- Sequence Pólya `seqPolya K` ($L > 0$) has Lipschitz constant $\frac{K}{L}$. -/
theorem lipschitzWith_seqPolya (K : ℕ) {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X] :
    LipschitzWith ((K : ℝ≥0) / (L : ℝ≥0)) (seqPolya K (L := L) (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hzero := (lipschitzWith_projStoreAddZero K (L := L) (X := X)).dist_le_mul x x'
  rw [dist_projStoreAddZero] at hzero
  push_cast at hzero ⊢
  have halg : (((L : ℝ) + (K : ℝ)) / (L : ℝ)) * dist x x' - dist x x' =
      ((K : ℝ) / (L : ℝ)) * dist x x' := by field_simp; ring
  linarith

/-! ### Factorization of Pólya drawing through sequence Pólya -/

private lemma acc_insertNth {N : ℕ} {X : Type*} (j : Fin (N + 1)) (z : X)
    (y : PiLp 1 (fun _ : Fin N ↦ X)) :
    acc (N + 1) (WithLp.toLp 1 (Fin.insertNth j z y)) =
      KantorovichSym.cons z (acc N y) := by
  classical
  refine KantorovichSym.ext_count fun w ↦ ?_
  rw [count_acc, KantorovichSym.count_cons, count_acc, Finset.card_filter, Finset.card_filter]
  change (∑ i : Fin (N + 1), if @Fin.insertNth N (fun _ ↦ X) j z y i = w then 1 else 0) = _
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  by_cases hzw : z = w <;> simp [hzw, eq_comm, Nat.add_comm]

private lemma expect_projStoreAdd_acc_snd {K L : ℕ} [NeZero L] [NeZero (L + K)] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) (y : PiLp 1 (fun _ : Fin K ↦ X))
    (g : KantorovichSym (K + 1) X → ℝ) :
    (projStoreAdd (WithLp.toLp 1 (x, y))).integral ((g ∘ acc (K + 1)) ∘ WithLp.snd) =
      (flrn ((acc L x).add (acc K y))).integral
        (fun z ↦ g (KantorovichSym.cons z (acc K y))) := by
  have hLK : ((L + K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne (L + K))
  have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero K)
  rw [expect_projStoreAdd]
  simp only [Function.comp_apply, toLp_fst, toLp_snd]
  have hsum_j :
      (∑ i : Fin (L + K), ∑ j : Fin (K + 1),
        g (acc (K + 1) (WithLp.toLp 1 (Fin.insertNth j (Fin.append x y i) y)))) =
      ((K + 1 : ℕ) : ℝ) *
        ∑ i : Fin (L + K), g (KantorovichSym.cons (Fin.append x y i) (acc K y)) := by
    simp_rw [acc_insertNth, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [hsum_j, KantorovichSym.add_acc_append, expect_flrn_acc]
  push_cast; field_simp

/-- Accumulating sequence Pólya `seqPolya K x` yields multiset Pólya `polya K (acc L x)` for
every $K \in \mathbb{N}$ and ordered tuple $x \in X^L$ ($L > 0$). -/
theorem map_acc_seqPolya (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (x : PiLp 1 (fun _ : Fin L ↦ X)) :
    (seqPolya K x).map (acc K) = polya K (acc L x) := by
  induction K with
  | zero => exact finiteProbMeasure_eq_of_unique _ _
  | succ K ih =>
    classical
    refine finiteProbMeasure_ext_integral fun g ↦ ?_
    let υ := acc L x
    have hLK_ne : L + K ≠ 0 := by have := NeZero.ne L; omega
    have : NeZero (L + K) := ⟨hLK_ne⟩
    have hLK : ((L + K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hLK_ne
    have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero K)
    have hmcK : (L.multichoose K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (multichoose_pos (L := L) K).ne'
    have hmcK1 : (L.multichoose (K + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (multichoose_pos (L := L) (K + 1)).ne'
    rw [FiniteProbMeasure.integral_map, seqPolya_def, FiniteProbMeasure.integral_map,
      projStoreAddZero_succ, FiniteProbMeasure.integral_bind, projStoreAddZero_eq_pure_prodWithLp,
      FiniteProbMeasure.integral_prodWithLp, FiniteProbMeasure.integral_dirac]
    have hstep1 :
        (seqPolya K x).integral (fun y ↦ (projStoreAdd (WithLp.toLp 1 (x, y))).integral
          ((g ∘ acc (K + 1)) ∘ WithLp.snd)) =
        ((seqPolya K x).map (acc K)).integral
          (fun φ ↦ (flrn (υ.add φ)).integral (fun z ↦ g (KantorovichSym.cons z φ))) := by
      rw [FiniteProbMeasure.integral_map]
      congr 1; funext y; exact expect_projStoreAdd_acc_snd x y g
    rw [hstep1, ih, FiniteProbMeasure.integral_eq_sum_support, supp_polya]
    have hstep2 :
        ∑ φ ∈ KantorovichSym.finsetSym K υ.supp,
          (polya K υ).toFun φ *
            (flrn (υ.add φ)).integral (fun z ↦ g (KantorovichSym.cons z φ)) =
        (∑ φ ∈ KantorovichSym.finsetSym K υ.supp, ∑ z ∈ υ.supp,
          (((υ.count z + φ.count z) *
            ∏ w ∈ υ.supp, (υ.count w).multichoose (φ.count w) : ℕ) : ℝ) *
            g (KantorovichSym.cons z φ)) / (((L + K) * L.multichoose K : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      have hsub : φ.supp ⊆ υ.supp := KantorovichSym.mem_finsetSym_iff.1 hφ
      have hsupp_add : (flrn (υ.add φ)).support = υ.supp := by
        rw [supp_flrn, KantorovichSym.supp_add, Finset.union_eq_left.2 hsub]
      rw [polya_apply_of_supp_subset hsub, FiniteProbMeasure.integral_eq_sum_support, hsupp_add,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [flrn_apply, KantorovichSym.count_add]; push_cast; field_simp
    rw [hstep2, sum_add_count_mul_prod_multichoose υ g, add_mul_multichoose L K,
      FiniteProbMeasure.integral_eq_sum_support, supp_polya]
    have hrhs :
        ∑ ψ ∈ KantorovichSym.finsetSym (K + 1) υ.supp, (polya (K + 1) υ).toFun ψ * g ψ =
          (∑ ψ ∈ KantorovichSym.finsetSym (K + 1) υ.supp,
            ((∏ w ∈ υ.supp, (υ.count w).multichoose (ψ.count w) : ℕ) : ℝ) * g ψ) /
            (L.multichoose (K + 1) : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ψ hψ ↦ by
        rw [polya_apply_of_supp_subset (KantorovichSym.mem_finsetSym_iff.1 hψ), div_mul_eq_mul_div]
    rw [hrhs]; push_cast; field_simp

/-- Multiset Pólya drawing `polya K υ` factors through arrangement `arr`, sequence Pólya
`seqPolya K`, and accumulation `acc K` for every $K \in \mathbb{N}$ and $\upsilon :
\mathrm{KantorovichSym}\,L\,X$ ($L > 0$). -/
theorem projStoreAddLem_iter (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) :
    polya K υ = ((arr υ).bind (seqPolya K)).map (acc K) := by
  refine finiteProbMeasure_ext_integral fun g ↦ ?_
  symm
  rw [FiniteProbMeasure.integral_map, FiniteProbMeasure.integral_bind,
    FiniteProbMeasure.integral_eq_sum_support]
  have hcongr :
      ∑ x ∈ (arr υ).support, (arr υ).toFun x * (seqPolya K x).integral (g ∘ acc K) =
        ∑ x ∈ (arr υ).support, (arr υ).toFun x * (polya K υ).integral g :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [← FiniteProbMeasure.integral_map, map_acc_seqPolya, (supp_arr υ x).1 hx]
  rw [hcongr, ← Finset.sum_mul, (arr υ).sum_support_eq_one, one_mul]

/-- Kleisli-channel factorization
$\mathrm{polya}[K] = \langle\mathrm{acc}\rangle \circ_{\mathcal{K}}
\mathrm{spol}[K] \circ_{\mathcal{K}} \mathrm{arr}$. -/
theorem polya_eq_kleisliComp (K : ℕ) {L : ℕ} [NeZero L] (X : Type*) :
    polya K (L := L) (X := X) =
      FiniteProbMeasure.kleisliComp arr
        (FiniteProbMeasure.kleisliComp (seqPolya K) (FiniteProbMeasure.detChannel (acc K))) := by
  funext υ
  rw [projStoreAddLem_iter K υ, FiniteProbMeasure.kleisliComp_apply]
  have hdet : ∀ μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)),
      μ.bind (FiniteProbMeasure.detChannel (acc K)) = μ.map (acc K) := fun μ ↦ by
    rw [FiniteProbMeasure.bind_eq_flatten_map, FiniteProbMeasure.detChannel_def,
      show (fun x ↦ FiniteProbMeasure.dirac (acc K x)) =
        FiniteProbMeasure.dirac ∘ acc K from rfl,
      ← FiniteProbMeasure.map_comp, FiniteProbMeasure.flatten_map_dirac]
  rw [← hdet, FiniteProbMeasure.bind_assoc, FiniteProbMeasure.kleisliComp_def]

/-! ### Shortness and isometry of Pólya drawing -/

/-- For every draw size $K \in \mathbb{N}$ and urn size $L > 0$, the Pólya channel `polya K` is
$1$-Lipschitz (short). -/
theorem lipschitzWith_polya (K : ℕ) {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X] :
    LipschitzWith 1 (polya K (L := L) (X := X)) := by
  by_cases hK : K = 0
  · subst hK
    refine LipschitzWith.mk_one fun υ υ' ↦ ?_
    rw [polya_zero, polya_zero, dist_self]; exact dist_nonneg
  · have : NeZero K := ⟨hK⟩
    have h1 := lipschitzWith_arr L X
    have h2 := (FiniteProbMeasure.lipschitzWith_bind
      (lipschitzWith_seqPolya K (L := L) (X := X))).comp h1
    have h3 := (FiniteProbMeasure.lipschitzWith_map (lipschitzWith_acc K X)).comp h2
    have hc : (1 / (K : ℝ≥0)) * (((K : ℝ≥0) / (L : ℝ≥0)) * (L : ℝ≥0)) = 1 := by
      have hLne : (L : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      have hKne : (K : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hK
      rw [div_mul_cancel₀ _ hLne, one_div_mul_cancel hKne]
    rw [hc] at h3
    have hfun :
        ((fun μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) ↦ μ.map (acc K)) ∘
          ((fun μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin L ↦ X)) ↦ μ.bind (seqPolya K)) ∘
            arr)) =
        polya K (L := L) (X := X) := by
      ext υ : 1; exact (projStoreAddLem_iter K υ).symm
    rwa [hfun] at h3

/-- For positive draw size $K > 0$ and urn size $L > 0$, the Pólya channel `polya K` is an
isometry with respect to the Kantorovich metric. -/
theorem polyaIsomThm {K L : ℕ} [NeZero K] [NeZero L] {X : Type*} [MetricSpace X] :
    Isometry (polya K (L := L) (X := X)) :=
  Isometry.of_dist_eq fun υ υ' ↦ le_antisymm
    (by simpa using (lipschitzWith_polya K (L := L) (X := X)).dist_le_mul υ υ')
    (dist_le_of_bind_flrn_eq_flrn (polyaFlrnProp υ) (polyaFlrnProp υ'))

/-- Exact Kantorovich distance preservation $d(\mathrm{polya}[K](\upsilon),
\mathrm{polya}[K](\upsilon')) = d(\upsilon, \upsilon')$ for $K, L > 0$. -/
theorem dist_polya {K L : ℕ} [NeZero K] [NeZero L] {X : Type*} [MetricSpace X]
    (υ υ' : KantorovichSym L X) :
    dist (polya K υ) (polya K υ') = dist υ υ' :=
  polyaIsomThm.dist_eq υ υ'

/-- Simp-normal Wasserstein distance preservation for `polya K` ($K, L > 0$). -/
@[simp]
theorem wassersteinDist_polya {K L : ℕ} [NeZero K] [NeZero L] {X : Type*}
    [MetricSpace X] (υ υ' : KantorovichSym L X) :
    (polya K υ).wassersteinDist (polya K υ') = dist υ υ' := by
  rw [← FiniteProbMeasure.dist_def, dist_polya]

end

end Papers.arxiv_2405_18182
