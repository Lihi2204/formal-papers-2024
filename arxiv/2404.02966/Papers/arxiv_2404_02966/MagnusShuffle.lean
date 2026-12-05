module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.MagnusLog
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Magnus Expansion: Chen Shuffle Product and Beta-Sum Permutation Expansion

This module proves the noncommutative Chen shuffle product for iterated simplex integrals
`simplexInt`, expands `((Dpoly A q t - 1)^r).coeff m` by descent sets, evaluates the elementary
Beta binomial sum `sum_superset_alt_inv`, and establishes the ordered-product permutation formula
`magnusTerm_eq_sum_permProd` for the `q`-th Magnus term `Ω_q(t)`.

## Main definitions

* `Papers.arxiv_2404_02966.descentSet`: descent set of a permutation `σ : Equiv.Perm (Fin q)`.
* `permProd`: ordered operator product `∏_k A(τ_{σ(k)})`.

## Main results

* `sum_superset_alt_inv`: alternating inverse-cardinality sum over supersets of a descent set.
* `magnusTerm_eq_sum_permProd`: ordered-product permutation expansion for `magnusTerm A q t`.
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section ChenShuffleAndBeta

/-- Descent set of a permutation `σ : Equiv.Perm (Fin q)` as a subset of `Fin (q - 1)`. -/
def descentSet {q : ℕ} (σ : Equiv.Perm (Fin q)) : Finset (Fin (q - 1)) :=
  Finset.univ.filter fun k : Fin (q - 1) =>
    (σ ⟨k.1 + 1, by omega⟩ : ℕ) < (σ ⟨k.1, by omega⟩ : ℕ)

/-- Membership characterization for `descentSet σ`. -/
lemma mem_descentSet {q : ℕ} {σ : Equiv.Perm (Fin q)} {k : Fin (q - 1)} :
    k ∈ descentSet σ ↔ (σ ⟨k.1 + 1, by omega⟩ : ℕ) < (σ ⟨k.1, by omega⟩ : ℕ) := by
  simp [descentSet]

lemma card_descentSet {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    (descentSet σ).card = permDescents σ := by
  rw [permDescents_eq]; rfl

/-- Ordered operator product along a permutation `σ : Equiv.Perm (Fin q)`. -/
def permProd {n q : ℕ} (A : ℝ → QubitOp n) (σ : Equiv.Perm (Fin q)) (τs : Fin q → ℝ) :
    QubitOp n :=
  (List.ofFn fun k : Fin q => A (τs (σ k))).prod

lemma permProd_eq {n q : ℕ} (A : ℝ → QubitOp n) (σ : Equiv.Perm (Fin q)) (τs : Fin q → ℝ) :
    permProd A σ τs = (List.ofFn fun k : Fin q => A (τs (σ k))).prod := by rfl

lemma continuous_permProd {n q : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    (σ : Equiv.Perm (Fin q)) : Continuous (permProd A σ) := by
  have hgen : ∀ (m : ℕ) (f : Fin m → Fin q),
      Continuous (fun τs : Fin q → ℝ => (List.ofFn fun k : Fin m => A (τs (f k))).prod) := by
    intro m
    induction m with
    | zero => intro f; simpa using continuous_const
    | succ m ih =>
      intro f
      have hfun : (fun τs : Fin q → ℝ => (List.ofFn fun k : Fin (m + 1) => A (τs (f k))).prod) =
          fun τs => A (τs (f 0)) * (List.ofFn fun k : Fin m => A (τs (f k.succ))).prod := by
        funext τs; simp [List.ofFn_succ]
      rw [hfun]
      exact (hA.comp (continuous_apply (f 0))).mul (ih fun k => f k.succ)
  exact hgen q σ

private lemma fin_strictMono_of_lt_succ {α : Type*} [Preorder α] {k : ℕ} {f : Fin k → α}
    (h : ∀ i : ℕ, (hi : i + 1 < k) → f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  intro x y hxy
  have hstep : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d + 1 < k) →
      f ⟨i, by omega⟩ < f ⟨i + d + 1, hi⟩ := by
    intro d
    induction d with
    | zero => intro i hi; exact h i hi
    | succ d ih =>
      intro i hi
      exact lt_trans (ih i (by omega)) (h (i + d + 1) (by omega))
  have hlt_xy : x.1 < y.1 := Fin.lt_def.mp hxy
  have hd : x.1 + (y.1 - x.1 - 1) + 1 = y.1 := by omega
  have hres := hstep (y.1 - x.1 - 1) x.1 (by omega)
  have hx : (⟨x.1, by omega⟩ : Fin k) = x := Fin.ext rfl
  have hy : (⟨x.1 + (y.1 - x.1 - 1) + 1, by omega⟩ : Fin k) = y := Fin.ext hd
  rwa [hx, hy] at hres

/-- Noncommutative Chen shuffle product for iterated simplex integrals:
`(simplexInt a f t) * (simplexInt b g t)` equals the sum over all `a`-element subsets
`I ⊆ Fin (a + b)` of `simplexInt (a + b) (fun τs => f (τs ∘ e_I) * g (τs ∘ e_{Iᶜ})) t`. -/
private lemma simplexInt_mul_simplexInt {n : ℕ} :
    ∀ (N a b : ℕ), a + b = N →
      ∀ {f : (Fin a → ℝ) → QubitOp n} {g : (Fin b → ℝ) → QubitOp n},
        Continuous f → Continuous g → ∀ t : ℝ,
        simplexInt a f t * simplexInt b g t =
          ∑ I ∈ (Finset.univ : Finset (Fin (a + b))).powersetCard a,
            if hI : I.card = a then
              simplexInt (a + b) (fun τs =>
                f (fun i => τs (I.orderIsoOfFin hI i).1) *
                g (fun j => τs (Iᶜ.orderIsoOfFin (by
                  rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j).1)) t
            else 0 := by
  intro N
  induction N with
  | zero =>
    intro a b hab f g _ _ t
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    simp only [Finset.card_empty, ↓reduceDIte, simplexInt_zero]
    change f Fin.elim0 * g Fin.elim0 = simplexInt 0 _ t
    rw [simplexInt_zero]
    exact congrArg₂ (· * ·) (congrArg f (funext fun i => i.elim0))
      (congrArg g (funext fun i => i.elim0))
  | succ N ih =>
    intro a b hab f g hf hg t
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        rw [Finset.powersetCard_zero, Finset.sum_singleton]
        simp only [Finset.card_empty, ↓reduceDIte, simplexInt_zero]
        have hzero : 0 + (b + 1) = b + 1 := zero_add _
        have hcast_eq : ∀ (m : ℕ) (h : m = b + 1) (F : (Fin m → ℝ) → QubitOp n),
            simplexInt m F t = simplexInt (b + 1) (fun xs => F (xs ∘ Fin.cast h)) t := by
          intro m hm; subst hm; intro F; rfl
        rw [hcast_eq (0 + (b + 1)) hzero, ← simplexInt_mul_left (b + 1) (f Fin.elim0) hg t]
        congr 1
        funext xs
        congr 1
        · exact congrArg f (funext fun i => i.elim0)
        · refine congrArg g (funext fun j => ?_)
          have hord : ∀ (s : Finset (Fin (0 + (b + 1)))) (hs : s.card = b + 1),
              ((s.orderIsoOfFin hs j).1 : ℕ) = j.1 := by
            intro s hs
            have hstrict : StrictMono (fun k : Fin (b + 1) => (s.orderIsoOfFin hs k).1.1) :=
              fun x y hxy => (s.orderIsoOfFin hs).strictMono hxy
            have hle_d : ∀ d : ℕ, (hd : d < b + 1) →
                d ≤ (s.orderIsoOfFin hs ⟨d, hd⟩).1.1 := by
              intro d
              induction d with
              | zero => intro _; exact Nat.zero_le _
              | succ d ihd =>
                intro hd
                have hlt := hstrict (show (⟨d, by omega⟩ : Fin (b + 1)) < ⟨d + 1, hd⟩ by
                  simp [Fin.lt_def])
                dsimp only at hlt
                have hprev := ihd (by omega)
                omega
            have hle : j.1 ≤ (s.orderIsoOfFin hs j).1.1 := hle_d j.1 j.2
            have hge_d : ∀ d : ℕ, (hd : d ≤ b) →
                (s.orderIsoOfFin hs ⟨b - d, by omega⟩).1.1 ≤ b - d := by
              intro d
              induction d with
              | zero => intro _; have := (s.orderIsoOfFin hs ⟨b, by omega⟩).1.2; omega
              | succ d ihd =>
                intro hd
                have hlt := hstrict (show (⟨b - (d + 1), by omega⟩ : Fin (b + 1)) <
                  ⟨b - d, by omega⟩ by simp [Fin.lt_def]; omega)
                dsimp only at hlt
                have hprev := ihd (by omega)
                omega
            have hge : (s.orderIsoOfFin hs j).1.1 ≤ j.1 := by
              simpa [show b - (b - j.1) = j.1 by omega] using hge_d (b - j.1) (by omega)
            exact le_antisymm hge hle
          exact congrArg xs (Fin.ext (by
            rw [Fin.val_cast]
            exact (hord _ _).symm))
    | succ a =>
      cases b with
      | zero =>
        have hcard_univ : (Finset.univ : Finset (Fin (a + 1 + 0))).card = a + 1 := by simp
        rw [show (Finset.univ : Finset (Fin (a + 1 + 0))).powersetCard (a + 1) = {Finset.univ} by
          ext I; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_singleton]
          exact ⟨fun h => Finset.eq_univ_of_card I (by rw [h, Fintype.card_fin]),
            fun h => by rw [h]; simp⟩]
        rw [Finset.sum_singleton]
        simp only [hcard_univ, ↓reduceDIte, simplexInt_zero]
        rw [← simplexInt_mul_right (a + 1) hf (g Fin.elim0) t]
        congr 1
        funext τs
        congr 1
        · refine congrArg f (funext fun i => congrArg τs (Fin.ext ?_))
          have hstrict : StrictMono (fun k : Fin (a + 1) =>
              ((Finset.univ : Finset (Fin (a + 1 + 0))).orderIsoOfFin hcard_univ k).1.1) :=
            fun x y hxy => (Finset.univ.orderIsoOfFin hcard_univ).strictMono hxy
          have hle_d : ∀ d : ℕ, (hd : d < a + 1) →
              d ≤ ((Finset.univ : Finset (Fin (a + 1 + 0))).orderIsoOfFin hcard_univ
                ⟨d, hd⟩).1.1 := by
            intro d
            induction d with
            | zero => intro _; exact Nat.zero_le _
            | succ d ihd =>
              intro hd
              have hlt := hstrict (show (⟨d, by omega⟩ : Fin (a + 1)) < ⟨d + 1, hd⟩ by
                simp [Fin.lt_def])
              dsimp only at hlt
              have hprev := ihd (by omega)
              omega
          have hle : i.1 ≤
              ((Finset.univ : Finset (Fin (a + 1 + 0))).orderIsoOfFin hcard_univ i).1.1 :=
            hle_d i.1 i.2
          have hge : ∀ d : ℕ, d ≤ a →
              ((Finset.univ : Finset (Fin (a + 1 + 0))).orderIsoOfFin hcard_univ
                ⟨a - d, by omega⟩).1.1 ≤ a - d := by
            intro d
            induction d with
            | zero =>
              intro _
              have := ((Finset.univ : Finset (Fin (a + 1 + 0))).orderIsoOfFin hcard_univ
                ⟨a, by omega⟩).1.2
              omega
            | succ d ihd =>
              intro hd
              have hlt := hstrict (show (⟨a - (d + 1), by omega⟩ : Fin (a + 1)) <
                ⟨a - d, by omega⟩ by simp [Fin.lt_def]; omega)
              dsimp only at hlt
              have hprev := ihd (by omega)
              omega
          exact (le_antisymm
            (by simpa [show a - (a - i.1) = i.1 by omega] using hge (a - i.1) (by omega)) hle).symm
        · exact congrArg g (funext fun j => j.elim0)
      | succ b =>
        -- Both `a + 1 ≥ 1` and `b + 1 ≥ 1`: differentiate both sides in `t` and apply FTC!
        let LHS : ℝ → QubitOp n := fun s => simplexInt (a + 1) f s * simplexInt (b + 1) g s
        let RHS : ℝ → QubitOp n := fun s =>
          ∑ I ∈ (Finset.univ : Finset (Fin ((a + 1) + (b + 1)))).powersetCard (a + 1),
            if hI : I.card = a + 1 then
              simplexInt ((a + 1) + (b + 1)) (fun τs =>
                f (fun i => τs (I.orderIsoOfFin hI i).1) *
                g (fun j => τs (Iᶜ.orderIsoOfFin (by
                  rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j).1)) s
            else 0
        have hLHS0 : LHS 0 = 0 := by simp [LHS, simplexInt_at_zero]
        have hRHS0 : RHS 0 = 0 := by
          refine Finset.sum_eq_zero fun I _ => ?_
          split_ifs
          · have hpos : (a + 1) + (b + 1) = (a + b + 1) + 1 := by omega
            have hcast : ∀ (m : ℕ) (h : m = (a + b + 1) + 1) (F : (Fin m → ℝ) → QubitOp n),
                simplexInt m F 0 = 0 := by
              intro m hm; subst hm; intro F; exact simplexInt_at_zero _ _
            exact hcast _ hpos _
          · rfl
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
          (f := fun u => LHS u - RHS u) (f' := fun _ => 0) (fun s _ => by
          have hL := (hasDerivAt_simplexInt_succ hf s).mul (hasDerivAt_simplexInt_succ hg s)
          -- Evaluate `RHS'(s)` by splitting each `I` depending on `0 ∈ I` or `0 ∉ I`
          let M : ℕ := a + b + 1
          have hM : (a + 1) + (b + 1) = M + 1 := by omega
          have hM1 : a + (b + 1) = M := by omega
          have hM2 : (a + 1) + b = M := by omega
          have hR_term :
              ∀ I ∈ (Finset.univ : Finset (Fin ((a + 1) + (b + 1)))).powersetCard (a + 1),
              HasDerivAt (fun u =>
                if hI : I.card = a + 1 then
                  simplexInt ((a + 1) + (b + 1)) (fun τs =>
                    f (fun i => τs (I.orderIsoOfFin hI i).1) *
                    g (fun j => τs (Iᶜ.orderIsoOfFin (by
                      rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j).1)) u
                else 0)
                (if hI : I.card = a + 1 then
                  simplexInt M (fun xs =>
                    let τs : Fin ((a + 1) + (b + 1)) → ℝ :=
                      fun idx => Fin.cons (α := fun _ => ℝ) s xs (Fin.cast hM idx)
                    f (fun i => τs (I.orderIsoOfFin hI i).1) *
                    g (fun j => τs (Iᶜ.orderIsoOfFin (by
                      rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j).1)) s
                else 0) s := by
            intro I hImem
            have hI : I.card = a + 1 := (Finset.mem_powersetCard.mp hImem).2
            simp only [hI, ↓reduceDIte]
            have hcast_eq : ∀ (m : ℕ) (hm : m = M + 1) (F : (Fin m → ℝ) → QubitOp n),
                (fun u => simplexInt m F u) =
                  fun u => simplexInt (M + 1) (fun ys => F (fun k => ys (Fin.cast hm k))) u := by
              intro m hm; subst hm; intro F; rfl
            rw [hcast_eq _ hM]
            refine hasDerivAt_simplexInt_succ (F := fun ys : Fin (M + 1) → ℝ =>
              f (fun i => ys (Fin.cast hM (I.orderIsoOfFin hI i).1)) *
              g (fun j => ys (Fin.cast hM (Iᶜ.orderIsoOfFin (by
                rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j).1))) ?_ s
            exact (hf.comp (continuous_pi fun i => continuous_apply _)).mul
              (hg.comp (continuous_pi fun j => continuous_apply _))
          have hR := HasDerivAt.fun_sum hR_term
          have hsum_eq : (∑ I ∈ (Finset.univ : Finset (Fin ((a + 1) + (b + 1)))).powersetCard
                (a + 1),
              if hI : I.card = a + 1 then
                simplexInt M (fun xs =>
                  let τs : Fin ((a + 1) + (b + 1)) → ℝ :=
                    fun idx => Fin.cons (α := fun _ => ℝ) s xs (Fin.cast hM idx)
                  f (fun i => τs (I.orderIsoOfFin hI i).1) *
                  g (fun j => τs (Iᶜ.orderIsoOfFin (by
                    rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j).1)) s
              else 0) =
              simplexInt a (fun xs => f (Fin.cons s xs)) s * simplexInt (b + 1) g s +
              simplexInt (a + 1) f s * simplexInt b (fun ys => g (Fin.cons s ys)) s := by
            rw [← Finset.sum_filter_add_sum_filter_not _
              (fun I : Finset (Fin ((a + 1) + (b + 1))) =>
                (0 : Fin ((a + 1) + (b + 1))) ∈ I)]
            congr 1
            · -- Subsets containing `0` match `ih a (b + 1)`
              have hf' : Continuous (fun xs : Fin a → ℝ => f (Fin.cons s xs)) :=
                hf.comp ((continuous_fin_cons a).comp (continuous_const.prodMk continuous_id))
              rw [ih a (b + 1) (by omega) hf' hg s]
              -- Bijection `I ↦ I' = { k : Fin (a + (b + 1)) | (k.succ cast) ∈ I }`
              let emb : Fin (a + (b + 1)) ↪ Fin ((a + 1) + (b + 1)) :=
                ⟨fun k => Fin.cast hM.symm (Fin.succ (Fin.cast hM1 k)),
                  fun x y h => by
                    have h' := congrArg Fin.val h
                    simp only [Fin.val_cast, Fin.val_succ, Nat.add_right_cancel_iff] at h'
                    exact Fin.ext h'⟩
              refine Finset.sum_bij
                (fun I _ => Finset.univ.filter fun k : Fin (a + (b + 1)) => emb k ∈ I)
                ?_ ?_ ?_ ?_
              · intro I hI
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
                rw [Finset.mem_powersetCard]
                refine ⟨Finset.subset_univ _, ?_⟩
                have hmap : (Finset.univ.filter fun k : Fin (a + (b + 1)) => emb k ∈ I).map emb =
                    I.erase 0 := by
                  ext x
                  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_erase]
                  constructor
                  · rintro ⟨k, hkI, rfl⟩
                    refine ⟨?_, hkI⟩
                    intro h0
                    have := congrArg Fin.val h0
                    simp [emb] at this
                  · rintro ⟨hx0, hxI⟩
                    have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
                    refine ⟨⟨x.1 - 1, by omega⟩, ?_, ?_⟩
                    · convert hxI using 1; ext; simp [emb]; omega
                    · ext; simp [emb]; omega
                have hcard := congrArg Finset.card hmap
                rw [Finset.card_map, Finset.card_erase_of_mem hI.2, hI.1.2] at hcard
                omega
              · intro I₁ hI₁ I₂ hI₂ hEq
                rw [Finset.mem_filter] at hI₁ hI₂
                ext x
                by_cases hx0 : x = 0
                · subst hx0; exact iff_of_true hI₁.2 hI₂.2
                · have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
                  let k : Fin (a + (b + 1)) := ⟨x.1 - 1, by omega⟩
                  have hk : emb k = x := by ext; simp [emb, k]; omega
                  have hmem := Finset.ext_iff.mp hEq k
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk] at hmem
                  exact hmem
              · intro J hJ
                rw [Finset.mem_powersetCard] at hJ
                let I : Finset (Fin ((a + 1) + (b + 1))) := insert 0 (J.map emb)
                have h0not : (0 : Fin ((a + 1) + (b + 1))) ∉ J.map emb := by
                  simp only [Finset.mem_map, not_exists, not_and]
                  intro k _ hk
                  have := congrArg Fin.val hk
                  simp [emb] at this
                refine ⟨I, ?_, ?_⟩
                · rw [Finset.mem_filter, Finset.mem_powersetCard]
                  refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
                  rw [Finset.card_insert_of_notMem h0not, Finset.card_map, hJ.2]
                · ext k
                  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_map]
                  constructor
                  · rintro (h0 | ⟨k', hk', hEq⟩)
                    · have := congrArg Fin.val h0; simp [emb] at this
                    · exact emb.injective hEq ▸ hk'
                  · intro hk; exact Or.inr ⟨k, hk, rfl⟩
              · intro I hI
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
                let J := Finset.univ.filter fun k : Fin (a + (b + 1)) => emb k ∈ I
                have hIcard : I.card = a + 1 := hI.1.2
                have hJcard : J.card = a := by
                  have hmap : J.map emb = I.erase 0 := by
                    ext x
                    simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_erase]
                    constructor
                    · rintro ⟨k, hkI, rfl⟩
                      exact ⟨fun h0 => by have := congrArg Fin.val h0; simp [emb] at this, hkI⟩
                    · rintro ⟨hx0, hxI⟩
                      have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
                      refine ⟨⟨x.1 - 1, by omega⟩, ?_, ?_⟩
                      · convert hxI using 1; ext; simp [emb]; omega
                      · ext; simp [emb]; omega
                  have hc := congrArg Finset.card hmap
                  rw [Finset.card_map, Finset.card_erase_of_mem hI.2, hIcard] at hc
                  omega
                have hJcard' :
                    (Finset.univ.filter fun k : Fin (a + (b + 1)) => emb k ∈ I).card = a :=
                  hJcard
                simp only [hIcard, hJcard', ↓reduceDIte]
                have hcast_M : ∀ (m : ℕ) (hm : m = M) (F : (Fin m → ℝ) → QubitOp n),
                    simplexInt m F s = simplexInt M (fun xs => F (xs ∘ Fin.cast hm)) s := by
                  intro m hm; subst hm; intro F; rfl
                rw [hcast_M (a + (b + 1)) hM1]
                congr 1
                funext xs
                -- Show `I.orderIsoOfFin` starts at `0` followed by `emb ∘ J.orderIsoOfFin`,
                -- and `Iᶜ.orderIsoOfFin` equals `emb ∘ Jᶜ.orderIsoOfFin`!
                have hI0 : (I.orderIsoOfFin hIcard 0).1 = 0 := by
                  have hle : I.orderIsoOfFin hIcard 0 ≤ ⟨0, hI.2⟩ := by
                    simpa using (I.orderIsoOfFin hIcard).monotone
                      (Fin.zero_le ((I.orderIsoOfFin hIcard).symm ⟨0, hI.2⟩))
                  exact Fin.ext (Nat.eq_zero_of_le_zero hle)
                have hIsucc : ∀ i : Fin a,
                    (I.orderIsoOfFin hIcard i.succ).1 = emb (J.orderIsoOfFin hJcard i).1 := by
                  let gφ : Fin (a + 1) → I :=
                    fun k => Fin.cases ⟨0, hI.2⟩
                      (fun i => ⟨emb (J.orderIsoOfFin hJcard i).1,
                        (Finset.mem_filter.mp (J.orderIsoOfFin hJcard i).2).2⟩) k
                  have hmono : StrictMono gφ := by
                    intro x y hxy
                    revert hxy
                    refine Fin.cases ?_ (fun i => ?_) x
                    · refine Fin.cases (fun hxy => absurd hxy (lt_irrefl _)) (fun j _ => ?_) y
                      change (0 : ℕ) < (emb (J.orderIsoOfFin hJcard j).1).1
                      simp [emb]
                    · refine Fin.cases (fun hxy => absurd hxy (Fin.not_lt_zero _))
                        (fun j hxy => ?_) y
                      have hij : i < j := Fin.succ_lt_succ_iff.mp hxy
                      have hlt := (J.orderIsoOfFin hJcard).strictMono hij
                      change (emb (J.orderIsoOfFin hJcard i).1).1 <
                        (emb (J.orderIsoOfFin hJcard j).1).1
                      exact Nat.succ_lt_succ hlt
                  have hsurj : Function.Surjective gφ :=
                    (Fintype.bijective_iff_injective_and_card gφ).mpr
                      ⟨hmono.injective, by rw [Fintype.card_fin, Fintype.card_coe, hIcard]⟩ |>.2
                  let φ : Fin (a + 1) ≃o I := StrictMono.orderIsoOfSurjective gφ hmono hsurj
                  have hφ : φ = I.orderIsoOfFin hIcard := Subsingleton.elim _ _
                  intro i
                  have h := congrArg (fun (e : Fin (a + 1) ≃o I) => (e i.succ).1) hφ
                  exact h.symm
                have hIc_card : Iᶜ.card = b + 1 := by
                  rw [Finset.card_compl, Fintype.card_fin, hIcard]; omega
                have hJc_card : Jᶜ.card = b + 1 := by
                  rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega
                have hIc : ∀ j : Fin (b + 1),
                    (Iᶜ.orderIsoOfFin hIc_card j).1 = emb (Jᶜ.orderIsoOfFin hJc_card j).1 := by
                  let gψ : Fin (b + 1) → ↥(Iᶜ) :=
                    fun j => ⟨emb (Jᶜ.orderIsoOfFin hJc_card j).1, by
                      have hnotJ := Finset.mem_compl.mp (Jᶜ.orderIsoOfFin hJc_card j).2
                      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hnotJ
                      exact Finset.mem_compl.mpr hnotJ⟩
                  have hmono : StrictMono gψ := by
                    intro x y hxy
                    have hlt := (Jᶜ.orderIsoOfFin hJc_card).strictMono hxy
                    change (emb (Jᶜ.orderIsoOfFin hJc_card x).1).1 <
                      (emb (Jᶜ.orderIsoOfFin hJc_card y).1).1
                    exact Nat.succ_lt_succ hlt
                  have hsurj : Function.Surjective gψ :=
                    (Fintype.bijective_iff_injective_and_card gψ).mpr
                      ⟨hmono.injective, by rw [Fintype.card_fin, Fintype.card_coe, hIc_card]⟩ |>.2
                  let ψ : Fin (b + 1) ≃o ↥(Iᶜ) := StrictMono.orderIsoOfSurjective gψ hmono hsurj
                  have hψ : ψ = Iᶜ.orderIsoOfFin hIc_card := Subsingleton.elim _ _
                  intro j
                  have h := congrArg (fun (e : Fin (b + 1) ≃o ↥(Iᶜ)) => (e j).1) hψ
                  exact h.symm
                have hcons_emb : ∀ k : Fin (a + (b + 1)),
                    Fin.cons (α := fun _ => ℝ) s xs (Fin.cast hM (emb k)) =
                      (xs ∘ Fin.cast hM1) k := fun k => by simp [emb, Function.comp_apply]
                congr 1
                · refine congrArg f (funext fun i => ?_)
                  refine Fin.cases ?_ (fun i' => ?_) i
                  · rw [hI0]; simp
                  · rw [hIsucc i', hcons_emb]; rfl
                · refine congrArg g (funext fun j => ?_)
                  rw [hIc j, hcons_emb]
            · -- Subsets NOT containing `0` match `ih (a + 1) b`
              have hg' : Continuous (fun ys : Fin b → ℝ => g (Fin.cons s ys)) :=
                hg.comp ((continuous_fin_cons b).comp (continuous_const.prodMk continuous_id))
              rw [ih (a + 1) b (by omega) hf hg' s]
              let emb : Fin ((a + 1) + b) ↪ Fin ((a + 1) + (b + 1)) :=
                ⟨fun k => Fin.cast hM.symm (Fin.succ (Fin.cast hM2 k)),
                  fun x y h => by
                    have h' := congrArg Fin.val h
                    simp only [Fin.val_cast, Fin.val_succ, Nat.add_right_cancel_iff] at h'
                    exact Fin.ext h'⟩
              refine Finset.sum_bij
                (fun I _ => Finset.univ.filter fun k : Fin ((a + 1) + b) => emb k ∈ I)
                ?_ ?_ ?_ ?_
              · intro I hI
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
                rw [Finset.mem_powersetCard]
                refine ⟨Finset.subset_univ _, ?_⟩
                have hmap : (Finset.univ.filter fun k : Fin ((a + 1) + b) => emb k ∈ I).map emb =
                    I := by
                  ext x
                  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨k, hkI, rfl⟩; exact hkI
                  · intro hxI
                    have hx0 : x ≠ 0 := fun h => hI.2 (h ▸ hxI)
                    have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
                    refine ⟨⟨x.1 - 1, by omega⟩, ?_, ?_⟩
                    · convert hxI using 1; ext; simp [emb]; omega
                    · ext; simp [emb]; omega
                have hcard := congrArg Finset.card hmap
                rw [Finset.card_map, hI.1.2] at hcard
                exact hcard
              · intro I₁ hI₁ I₂ hI₂ hEq
                rw [Finset.mem_filter] at hI₁ hI₂
                ext x
                by_cases hx0 : x = 0
                · subst hx0; exact iff_of_false hI₁.2 hI₂.2
                · have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
                  let k : Fin ((a + 1) + b) := ⟨x.1 - 1, by omega⟩
                  have hk : emb k = x := by ext; simp [emb, k]; omega
                  have hmem := Finset.ext_iff.mp hEq k
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk] at hmem
                  exact hmem
              · intro J hJ
                rw [Finset.mem_powersetCard] at hJ
                let I : Finset (Fin ((a + 1) + (b + 1))) := J.map emb
                have h0not : (0 : Fin ((a + 1) + (b + 1))) ∉ I := by
                  simp only [I, Finset.mem_map, not_exists, not_and]
                  intro k _ hk
                  have := congrArg Fin.val hk
                  simp [emb] at this
                refine ⟨I, ?_, ?_⟩
                · rw [Finset.mem_filter, Finset.mem_powersetCard]
                  exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hJ.2]⟩, h0not⟩
                · ext k
                  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
                  exact ⟨fun ⟨k', hk', hEq⟩ => emb.injective hEq ▸ hk', fun hk => ⟨k, hk, rfl⟩⟩
              · intro I hI
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
                let J := Finset.univ.filter fun k : Fin ((a + 1) + b) => emb k ∈ I
                have hIcard : I.card = a + 1 := hI.1.2
                have hJcard : J.card = a + 1 := by
                  have hmap : J.map emb = I := by
                    ext x
                    simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨k, hkI, rfl⟩; exact hkI
                    · intro hxI
                      have hx0 : x ≠ 0 := fun h => hI.2 (h ▸ hxI)
                      have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
                      refine ⟨⟨x.1 - 1, by omega⟩, ?_, ?_⟩
                      · convert hxI using 1; ext; simp [emb]; omega
                      · ext; simp [emb]; omega
                  have hc := congrArg Finset.card hmap
                  rw [Finset.card_map, hIcard] at hc
                  exact hc
                have hJcard' :
                    (Finset.univ.filter fun k : Fin ((a + 1) + b) => emb k ∈ I).card = a + 1 :=
                  hJcard
                simp only [hIcard, hJcard', ↓reduceDIte]
                have hcast_M : ∀ (m : ℕ) (hm : m = M) (F : (Fin m → ℝ) → QubitOp n),
                    simplexInt m F s = simplexInt M (fun xs => F (xs ∘ Fin.cast hm)) s := by
                  intro m hm; subst hm; intro F; rfl
                rw [hcast_M ((a + 1) + b) hM2]
                congr 1
                funext xs
                have hIemb : ∀ i : Fin (a + 1),
                    (I.orderIsoOfFin hIcard i).1 = emb (J.orderIsoOfFin hJcard i).1 := by
                  let gφ : Fin (a + 1) → I :=
                    fun i => ⟨emb (J.orderIsoOfFin hJcard i).1,
                      (Finset.mem_filter.mp (J.orderIsoOfFin hJcard i).2).2⟩
                  have hmono : StrictMono gφ := by
                    intro x y hxy
                    have hlt := (J.orderIsoOfFin hJcard).strictMono hxy
                    change (emb (J.orderIsoOfFin hJcard x).1).1 <
                      (emb (J.orderIsoOfFin hJcard y).1).1
                    exact Nat.succ_lt_succ hlt
                  have hsurj : Function.Surjective gφ :=
                    (Fintype.bijective_iff_injective_and_card gφ).mpr
                      ⟨hmono.injective, by rw [Fintype.card_fin, Fintype.card_coe, hIcard]⟩ |>.2
                  let φ : Fin (a + 1) ≃o I := StrictMono.orderIsoOfSurjective gφ hmono hsurj
                  have hφ : φ = I.orderIsoOfFin hIcard := Subsingleton.elim _ _
                  intro i
                  have h := congrArg (fun (e : Fin (a + 1) ≃o I) => (e i).1) hφ
                  exact h.symm
                have hIc_card : Iᶜ.card = b + 1 := by
                  rw [Finset.card_compl, Fintype.card_fin, hIcard]; omega
                have hJc_card : Jᶜ.card = b := by
                  rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega
                have h0Ic : (0 : Fin ((a + 1) + (b + 1))) ∈ Iᶜ := Finset.mem_compl.mpr hI.2
                have hIc0 : (Iᶜ.orderIsoOfFin hIc_card 0).1 = 0 := by
                  have hle : Iᶜ.orderIsoOfFin hIc_card 0 ≤ ⟨0, h0Ic⟩ := by
                    simpa using (Iᶜ.orderIsoOfFin hIc_card).monotone
                      (Fin.zero_le ((Iᶜ.orderIsoOfFin hIc_card).symm ⟨0, h0Ic⟩))
                  exact Fin.ext (Nat.eq_zero_of_le_zero hle)
                have hIc_succ : ∀ j : Fin b,
                    (Iᶜ.orderIsoOfFin hIc_card j.succ).1 = emb (Jᶜ.orderIsoOfFin hJc_card j).1 := by
                  let gψ : Fin (b + 1) → ↥(Iᶜ) :=
                    fun k => Fin.cases ⟨0, h0Ic⟩
                      (fun j => ⟨emb (Jᶜ.orderIsoOfFin hJc_card j).1, by
                        have hnotJ := Finset.mem_compl.mp (Jᶜ.orderIsoOfFin hJc_card j).2
                        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hnotJ
                        exact Finset.mem_compl.mpr hnotJ⟩) k
                  have hmono : StrictMono gψ := by
                    intro x y hxy
                    revert hxy
                    refine Fin.cases ?_ (fun i => ?_) x
                    · refine Fin.cases (fun hxy => absurd hxy (lt_irrefl _)) (fun j _ => ?_) y
                      change (0 : ℕ) < (emb (Jᶜ.orderIsoOfFin hJc_card j).1).1
                      simp [emb]
                    · refine Fin.cases (fun hxy => absurd hxy (Fin.not_lt_zero _))
                        (fun j hxy => ?_) y
                      have hij : i < j := Fin.succ_lt_succ_iff.mp hxy
                      have hlt := (Jᶜ.orderIsoOfFin hJc_card).strictMono hij
                      change (emb (Jᶜ.orderIsoOfFin hJc_card i).1).1 <
                        (emb (Jᶜ.orderIsoOfFin hJc_card j).1).1
                      exact Nat.succ_lt_succ hlt
                  have hsurj : Function.Surjective gψ :=
                    (Fintype.bijective_iff_injective_and_card gψ).mpr
                      ⟨hmono.injective, by rw [Fintype.card_fin, Fintype.card_coe, hIc_card]⟩ |>.2
                  let ψ : Fin (b + 1) ≃o ↥(Iᶜ) := StrictMono.orderIsoOfSurjective gψ hmono hsurj
                  have hψ : ψ = Iᶜ.orderIsoOfFin hIc_card := Subsingleton.elim _ _
                  intro j
                  have h := congrArg (fun (e : Fin (b + 1) ≃o ↥(Iᶜ)) => (e j.succ).1) hψ
                  exact h.symm
                have hcons_emb : ∀ k : Fin ((a + 1) + b),
                    Fin.cons (α := fun _ => ℝ) s xs (Fin.cast hM (emb k)) =
                      (xs ∘ Fin.cast hM2) k := fun k => by simp [emb, Function.comp_apply]
                congr 1
                · refine congrArg f (funext fun i => ?_)
                  rw [hIemb i, hcons_emb]
                · refine congrArg g (funext fun j => ?_)
                  refine Fin.cases ?_ (fun j' => ?_) j
                  · rw [hIc0]; simp
                  · rw [hIc_succ j', hcons_emb]; rfl
          rw [hsum_eq] at hR
          have hsub := hL.sub hR
          rw [sub_self] at hsub
          exact hsub)
          intervalIntegrable_const
        rw [intervalIntegral.integral_zero, hLHS0, hRHS0, sub_zero, sub_zero] at hftc
        exact sub_eq_zero.mp hftc.symm

/-- Expanding `((Dpoly A q t - 1)^r).coeff m` by `(r - 1)`-element cut-sets `S ⊆ Fin (m - 1)`
and permutations `σ` whose descents lie inside `S`. -/
private lemma dysonSubOne_pow_coeff {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {q : ℕ} (t : ℝ) :
    ∀ (r : ℕ), 1 ≤ r → ∀ (m : ℕ) (hm : m < q + 1), 1 ≤ m →
      ((Dpoly A q t - 1) ^ r).coeff ⟨m, hm⟩ =
        ∑ S ∈ (Finset.univ : Finset (Fin (m - 1))).powersetCard (r - 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => descentSet σ ⊆ S),
            simplexInt m (permProd A σ) t := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro _ m hm hm1
    cases r with
    | zero =>
      rw [pow_one, Finset.powersetCard_zero, Finset.sum_singleton]
      have hcoeff : (Dpoly A q t - 1).coeff ⟨m, hm⟩ = dysonTermLeft A m t := by
        rw [truncPoly_coeff_sub, Dpoly_coeff, truncPoly_coeff_one]
        simp [show m ≠ 0 by omega]
      rw [hcoeff, dysonTermLeft_eq_simplexInt hA m t]
      have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => descentSet σ ⊆ ∅) = {1} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_empty,
          Finset.mem_singleton]
        constructor
        · intro hemp
          have hmono : StrictMono (σ : Fin m → Fin m) := by
            refine fin_strictMono_of_lt_succ fun k hk => ?_
            have hnot : (⟨k, by omega⟩ : Fin (m - 1)) ∉ descentSet σ := by rw [hemp]; simp
            simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            have hne : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, hk⟩ :=
              fun h => by have := congrArg Fin.val (σ.injective h); simp at this
            have hval : (σ ⟨k, by omega⟩ : ℕ) ≠ (σ ⟨k + 1, hk⟩ : ℕ) :=
              fun h => hne (Fin.ext h)
            exact Fin.lt_def.mpr (by omega)
          have hord : StrictMono.orderIsoOfSurjective (σ : Fin m → Fin m) hmono σ.surjective =
              OrderIso.refl (Fin m) := Subsingleton.elim _ _
          ext x
          exact congrArg (fun (e : Fin m ≃o Fin m) => (e x).1) hord
        · intro h1; subst h1
          ext k
          simp [descentSet]
      rw [hfilt, Finset.sum_singleton]
      rfl
    | succ r =>
      have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
      rw [pow_succ', truncPoly_coeff_mul]
      -- Restrict `(i, j)` to `1 ≤ a ≤ m - 1` with `i = a, j = m - a`
      have hsum_split : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
          if i.1 + j.1 = m then
            (Dpoly A q t - 1).coeff i * ((Dpoly A q t - 1) ^ (r + 1)).coeff j
          else 0) =
          ∑ a ∈ Finset.Icc 1 (m - 1),
            dysonTermLeft A a t *
              ∑ S' ∈ (Finset.univ : Finset (Fin (m - a - 1))).powersetCard r,
                ∑ σ' ∈ Finset.univ.filter (fun σ' : Equiv.Perm (Fin (m - a)) => descentSet σ' ⊆ S'),
                  simplexInt (m - a) (permProd A σ') t := by
        have hdrop : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
            if i.1 + j.1 = m then
              (Dpoly A q t - 1).coeff i * ((Dpoly A q t - 1) ^ (r + 1)).coeff j
            else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => 1 ≤ i.1 ∧ i.1 ≤ m - 1),
              (Dpoly A q t - 1).coeff i *
                ((Dpoly A q t - 1) ^ (r + 1)).coeff ⟨m - i.1, by omega⟩ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ m - 1
          · simp only [hi, and_self, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨m - i.1, by omega⟩]
            · simp [show i.1 + (m - i.1) = m by omega]
            · intro j _ hne; split_ifs with h
              · exact (hne (Fin.ext (by dsimp only; omega))).elim
              · rfl
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hij
            · by_cases hi0 : i.1 = 0
              · have hD0 : (Dpoly A q t - 1).coeff i = 0 := by
                  rw [truncPoly_coeff_sub, Dpoly_coeff, truncPoly_coeff_one]
                  simp [hi0, dysonTermLeft_zero]
                rw [hD0, zero_mul]
              · have hj0 : j.1 = 0 := by omega
                have hD0 : (Dpoly A q t - 1).coeff ⟨0, Nat.succ_pos q⟩ = 0 := by
                  rw [truncPoly_coeff_sub, Dpoly_coeff, truncPoly_coeff_one]
                  simp [dysonTermLeft_zero]
                rw [truncPoly_pow_coeff_zero_of_lt hD0 (r + 1) j (by omega), mul_zero]
            · rfl
        rw [hdrop]
        refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_Icc.mpr hi.2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha
          rw [Finset.mem_Icc] at ha
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
        · intro i hi
          rw [Finset.mem_filter] at hi
          have hDi : (Dpoly A q t - 1).coeff i = dysonTermLeft A i.1 t := by
            rw [truncPoly_coeff_sub, Dpoly_coeff, truncPoly_coeff_one]
            simp [show i.1 ≠ 0 by omega]
          rw [hDi, ih hr1 (m - i.1) (by omega) (by omega)]
          simp
      rw [hsum_split]
      -- Expand each `dysonTermLeft A a t * simplexInt (m - a) (permProd A σ') t` via Chen shuffle
      have hterm : ∀ a ∈ Finset.Icc 1 (m - 1),
          dysonTermLeft A a t *
            ∑ S' ∈ (Finset.univ : Finset (Fin (m - a - 1))).powersetCard r,
              ∑ σ' ∈ Finset.univ.filter (fun σ' : Equiv.Perm (Fin (m - a)) => descentSet σ' ⊆ S'),
                simplexInt (m - a) (permProd A σ') t =
          ∑ S ∈ ((Finset.univ : Finset (Fin (m - 1))).powersetCard (r + 1)).filter
              (fun S => ∃ hne : S.Nonempty, (S.min' hne).1 = a - 1),
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => descentSet σ ⊆ S),
              simplexInt m (permProd A σ) t := by
        intro a ha
        rcases Finset.mem_Icc.mp ha with ⟨ha1, ham⟩
        rw [Finset.mul_sum]
        -- Bijection between `S' ∈ powersetCard r (Fin (m - a - 1))` and `S` with `min' S = a - 1`
        let shift : Fin (m - a - 1) ↪ Fin (m - 1) :=
          ⟨fun k => ⟨k.1 + a, by omega⟩, fun x y h => Fin.ext (by
            have := congrArg Fin.val h; simp at this; omega)⟩
        let aCut : Fin (m - 1) := ⟨a - 1, by omega⟩
        have hshift : ∀ k : Fin (m - a - 1), (shift k).1 = k.1 + a := fun _ => rfl
        have haCut : aCut.1 = a - 1 := rfl
        refine Finset.sum_bij (fun S' _ => insert aCut (S'.map shift)) ?_ ?_ ?_ ?_
        · intro S' hS'
          rw [Finset.mem_powersetCard] at hS'
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          have ha_not : aCut ∉ S'.map shift := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro k _ hk
            have := congrArg Fin.val hk
            rw [hshift, haCut] at this
            omega
          have hne : (insert aCut (S'.map shift)).Nonempty := Finset.insert_nonempty _ _
          refine ⟨⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem ha_not, Finset.card_map, hS'.2]⟩, hne, ?_⟩
          have hmin : (insert aCut (S'.map shift)).min' hne = aCut := by
            refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) ?_
            refine Finset.le_min' _ _ _ fun x hx => ?_
            rcases Finset.mem_insert.mp hx with rfl | hxmap
            · exact le_rfl
            · rcases Finset.mem_map.mp hxmap with ⟨k, _, rfl⟩
              exact Fin.le_def.mpr (by rw [hshift, haCut]; omega)
          rw [hmin]
        · intro S₁ _ S₂ _ hEq
          ext k
          have hmem := Finset.ext_iff.mp hEq (shift k)
          simp only [Finset.mem_insert, Finset.mem_map] at hmem
          have hne : shift k ≠ aCut := fun h => by
            have hval := congrArg Fin.val h
            rw [hshift, haCut] at hval
            clear hmem hEq
            omega
          simp only [hne, false_or] at hmem
          exact ⟨fun hk => by rcases hmem.mp ⟨k, hk, rfl⟩ with ⟨k', hk', heq⟩
                              exact shift.injective heq ▸ hk',
            fun hk => by rcases hmem.mpr ⟨k, hk, rfl⟩ with ⟨k', hk', heq⟩
                         exact shift.injective heq ▸ hk'⟩
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rcases hS with ⟨⟨_, hScard⟩, hne, hmin_val⟩
          have hmin_eq : S.min' hne = aCut := Fin.ext hmin_val
          have haS : aCut ∈ S := hmin_eq ▸ Finset.min'_mem S hne
          let S' : Finset (Fin (m - a - 1)) :=
            Finset.univ.filter fun k => shift k ∈ S
          have hmap : S'.map shift = S.erase aCut := by
            ext x
            simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]
            constructor
            · rintro ⟨k, hkS, rfl⟩
              exact ⟨fun h => by
                have := congrArg Fin.val h
                rw [hshift, haCut] at this; omega, hkS⟩
            · rintro ⟨hxne, hxS⟩
              have hle : aCut ≤ x := hmin_eq ▸ Finset.min'_le S x hxS
              have hgt : a - 1 < x.1 := lt_of_le_of_ne hle (fun h => hxne (Fin.ext h.symm))
              refine ⟨⟨x.1 - a, by omega⟩, ?_, ?_⟩
              · convert hxS using 1
                ext; rw [hshift]; simp; omega
              · ext; rw [hshift]; simp; omega
          refine ⟨S', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · have hc := congrArg Finset.card hmap
            rw [Finset.card_map, Finset.card_erase_of_mem haS, hScard] at hc
            omega
          · rw [hmap, Finset.insert_erase haS]
        · intro S' hS'
          rw [Finset.mul_sum]
          let S : Finset (Fin (m - 1)) := insert aCut (S'.map shift)
          have hma : a + (m - a) = m := Nat.add_sub_of_le (by omega)
          have hshuf : ∀ σ' ∈ Finset.univ.filter
              (fun σ' : Equiv.Perm (Fin (m - a)) => descentSet σ' ⊆ S'),
              dysonTermLeft A a t * simplexInt (m - a) (permProd A σ') t =
              ∑ I ∈ (Finset.univ : Finset (Fin (a + (m - a)))).powersetCard a,
                if hI : I.card = a then
                  simplexInt (a + (m - a)) (fun τs =>
                    (List.ofFn fun i : Fin a => A (τs (I.orderIsoOfFin hI i).1)).prod *
                    permProd A σ' (fun j => τs (Iᶜ.orderIsoOfFin (by
                      rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j).1)) t
                else 0 := by
            intro σ' _
            rw [dysonTermLeft_eq_simplexInt hA a t]
            have hf_cont : Continuous (fun xs : Fin a → ℝ =>
                (List.ofFn fun i : Fin a => A (xs i)).prod) :=
              continuous_permProd hA (Equiv.refl (Fin a))
            exact simplexInt_mul_simplexInt (a + (m - a)) a (m - a) rfl hf_cont
              (continuous_permProd hA σ') t
          rw [Finset.sum_congr rfl hshuf]
          -- Re-index `(σ', I)` bijectively to `σ : Perm (Fin m)` with `descentSet σ ⊆ S`!
          rw [Finset.sum_sigma'
            (Finset.univ.filter fun σ' : Equiv.Perm (Fin (m - a)) => descentSet σ' ⊆ S')
            (fun _ => (Finset.univ : Finset (Fin (a + (m - a)))).powersetCard a)
            (fun σ' I => if hI : I.card = a then
              simplexInt (a + (m - a)) (fun τs =>
                (List.ofFn fun i : Fin a => A (τs (I.orderIsoOfFin hI i).1)).prod *
                permProd A σ' (fun j => τs (Iᶜ.orderIsoOfFin (by
                  rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j).1)) t
            else 0)]
          -- Construct the permutation `glue σ' I hI : Equiv.Perm (Fin m)`
          let glue : (σ' : Equiv.Perm (Fin (m - a))) →
              (I : Finset (Fin (a + (m - a)))) → (hI : I.card = a) → Equiv.Perm (Fin m) :=
            fun σ' I hI =>
              let eI := I.orderIsoOfFin hI
              let eIc := Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega)
              let fwd : Fin m → Fin m := fun k =>
                if hk : k.1 < a then Fin.cast hma (eI ⟨k.1, hk⟩).1
                else Fin.cast hma (eIc (σ' ⟨k.1 - a, by omega⟩)).1
              Equiv.ofBijective fwd ((Finite.injective_iff_bijective).mp fun x y hxy => by
                dsimp only [fwd] at hxy
                by_cases hx : x.1 < a <;> by_cases hy : y.1 < a
                · simp only [hx, hy, ↓reduceDIte] at hxy
                  have heq := eI.injective (Subtype.ext (Fin.cast_injective hma hxy))
                  have hval := congrArg Fin.val heq
                  exact Fin.ext (by dsimp only at hval; exact hval)
                · simp only [hx, hy, ↓reduceDIte] at hxy
                  have hm1 := (eI ⟨x.1, hx⟩).2
                  have hm2 := Finset.mem_compl.mp (eIc (σ' ⟨y.1 - a, by omega⟩)).2
                  exact (hm2 (Fin.cast_injective hma hxy ▸ hm1)).elim
                · simp only [hx, hy, ↓reduceDIte] at hxy
                  have hm1 := Finset.mem_compl.mp (eIc (σ' ⟨x.1 - a, by omega⟩)).2
                  have hm2 := (eI ⟨y.1, hy⟩).2
                  exact (hm1 (Fin.cast_injective hma hxy.symm ▸ hm2)).elim
                · simp only [hx, hy, ↓reduceDIte] at hxy
                  have heq :=
                    σ'.injective (eIc.injective (Subtype.ext (Fin.cast_injective hma hxy)))
                  have hval := congrArg Fin.val heq
                  dsimp only at hval
                  exact Fin.ext (by omega))
          refine Finset.sum_bij
            (fun x hx => glue x.1 x.2 (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).2).2)
            ?_ ?_ ?_ ?_
          · rintro ⟨σ', I⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_powersetCard] at hx
            rcases hx with ⟨hσ', _, hI⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun k hk => ?_⟩
            simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            by_cases hklt : k.1 + 1 < a
            · -- Cannot have a descent inside the strictly-increasing first `a` positions!
              have h1 : (glue σ' I hI ⟨k.1 + 1, by omega⟩ : ℕ) =
                  ((I.orderIsoOfFin hI ⟨k.1 + 1, hklt⟩).1 : ℕ) := by
                simp [glue, hklt]
              have h2 : (glue σ' I hI ⟨k.1, by omega⟩ : ℕ) =
                  ((I.orderIsoOfFin hI ⟨k.1, by omega⟩).1 : ℕ) := by
                simp [glue, show k.1 < a by omega]
              rw [h1, h2] at hk
              have hinc := (I.orderIsoOfFin hI).strictMono
                (show (⟨k.1, by omega⟩ : Fin a) < ⟨k.1 + 1, hklt⟩ by simp [Fin.lt_def])
              exact absurd hk (not_lt.mpr (le_of_lt hinc))
            · by_cases hkeq : k.1 = a - 1
              · have hk_eq : k = aCut := Fin.ext hkeq
                rw [hk_eq]; exact Finset.mem_insert_self _ _
              · have hka : a ≤ k.1 := by omega
                have hnot1 : ¬ k.1 < a := by omega
                have hnot2 : ¬ k.1 + 1 < a := by omega
                have h1 : (glue σ' I hI ⟨k.1 + 1, by omega⟩ : ℕ) =
                    ((Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega)
                      (σ' ⟨k.1 + 1 - a, by omega⟩)).1 : ℕ) := by
                  simp [glue, hnot2]
                have h2 : (glue σ' I hI ⟨k.1, by omega⟩ : ℕ) =
                    ((Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega)
                      (σ' ⟨k.1 - a, by omega⟩)).1 : ℕ) := by
                  simp [glue, hnot1]
                rw [h1, h2] at hk
                have hlt' : (σ' ⟨k.1 - a + 1, by omega⟩ : ℕ) < (σ' ⟨k.1 - a, by omega⟩ : ℕ) := by
                  have hIc_card : Iᶜ.card = m - a := by
                    rw [Finset.card_compl, Fintype.card_fin, hI]; omega
                  let heIc := Iᶜ.orderIsoOfFin hIc_card
                  have hlt_fin : heIc (σ' ⟨k.1 - a + 1, by omega⟩) <
                      heIc (σ' ⟨k.1 - a, by omega⟩) := by
                    have heq_idx : (⟨k.1 + 1 - a, by omega⟩ : Fin (m - a)) =
                        ⟨k.1 - a + 1, by omega⟩ := Fin.ext (by simp; omega)
                    rw [← heq_idx]; exact hk
                  exact heIc.lt_iff_lt.mp hlt_fin
                have hmem' : (⟨k.1 - a, by omega⟩ : Fin (m - a - 1)) ∈ S' :=
                  hσ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
                refine Finset.mem_insert_of_mem
                  (Finset.mem_map.mpr ⟨⟨k.1 - a, by omega⟩, hmem', ?_⟩)
                ext; rw [hshift]; simp; omega
          · rintro ⟨σ₁, I₁⟩ hx₁ ⟨σ₂, I₂⟩ hx₂ hEq
            have hI₁ : I₁.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx₁).2).2
            have hI₂ : I₂.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx₂).2).2
            have hIeq : I₁ = I₂ := by
              ext z
              constructor
              · intro hz
                let idx := (I₁.orderIsoOfFin hI₁).symm ⟨z, hz⟩
                have hval := congrArg (fun (e : Equiv.Perm (Fin m)) =>
                  e ⟨idx.1, by omega⟩) hEq
                simp only [glue, Equiv.ofBijective_apply, idx.2, ↓reduceDIte] at hval
                have hcast := Fin.cast_injective hma hval
                have hz_eq : z = (I₁.orderIsoOfFin hI₁ idx).1 := by
                  simp [idx]
                have hidx_eq : (⟨idx.1, idx.2⟩ : Fin a) = idx := Fin.ext rfl
                rw [hidx_eq] at hcast
                rw [hz_eq, hcast]
                exact (I₂.orderIsoOfFin hI₂ idx).2
              · intro hz
                let idx := (I₂.orderIsoOfFin hI₂).symm ⟨z, hz⟩
                have hval := congrArg (fun (e : Equiv.Perm (Fin m)) =>
                  e ⟨idx.1, by omega⟩) hEq
                simp only [glue, Equiv.ofBijective_apply, idx.2, ↓reduceDIte] at hval
                have hcast := Fin.cast_injective hma hval
                have hz_eq : z = (I₂.orderIsoOfFin hI₂ idx).1 := by
                  simp [idx]
                have hidx_eq : (⟨idx.1, idx.2⟩ : Fin a) = idx := Fin.ext rfl
                rw [hidx_eq] at hcast
                rw [hz_eq, ← hcast]
                exact (I₁.orderIsoOfFin hI₁ idx).2
            subst hIeq
            have hσeq : σ₁ = σ₂ := by
              ext j
              have hval := congrArg (fun (e : Equiv.Perm (Fin m)) =>
                e ⟨j.1 + a, by omega⟩) hEq
              simp only [glue, Equiv.ofBijective_apply,
                show ¬ j.1 + a < a by omega, ↓reduceDIte, Nat.add_sub_cancel] at hval
              have hcast := Fin.cast_injective hma hval
              exact congrArg Fin.val ((I₁ᶜ.orderIsoOfFin _).injective (Subtype.ext hcast))
            subst hσeq; rfl
          · intro σ hσ
            rw [Finset.mem_filter] at hσ
            have hσS : descentSet σ ⊆ S := hσ.2
            let I : Finset (Fin (a + (m - a))) :=
              (Finset.univ : Finset (Fin a)).image fun i => Fin.cast hma.symm (σ ⟨i.1, by omega⟩)
            have hIcard : I.card = a := by
              rw [Finset.card_image_of_injective _ (fun x y h => by
                have h1 := σ.injective (Fin.cast_injective hma.symm h)
                have h2 := congrArg Fin.val h1
                exact Fin.ext (by dsimp only at h2; exact h2)),
                Finset.card_univ, Fintype.card_fin]
            let fI : Fin a → I := fun i =>
              ⟨Fin.cast hma.symm (σ ⟨i.1, by omega⟩),
                Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
            have hσ_inc : StrictMono fI := by
              refine fin_strictMono_of_lt_succ fun k hk => ?_
              have hnotS : (⟨k, by omega⟩ : Fin (m - 1)) ∉ S := by
                simp only [S, Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
                refine ⟨fun h => by
                    have := congrArg Fin.val h
                    rw [haCut] at this; simp at this; omega,
                  fun x _ hx => by
                    have := congrArg Fin.val hx
                    rw [hshift] at this; simp at this; omega⟩
              have hnotd : (⟨k, by omega⟩ : Fin (m - 1)) ∉ descentSet σ :=
                fun h => hnotS (hσS h)
              simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotd
              have hne : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, by omega⟩ :=
                fun h => by have := congrArg Fin.val (σ.injective h); simp at this
              have hval : (σ ⟨k, by omega⟩ : ℕ) ≠ (σ ⟨k + 1, by omega⟩ : ℕ) :=
                fun h => hne (Fin.ext h)
              exact Fin.lt_def.mpr (by simp [fI]; omega)
            have hI_eq : ∀ i : Fin a, (I.orderIsoOfFin hIcard i).1 =
                Fin.cast hma.symm (σ ⟨i.1, by omega⟩) := by
              have hsurj : Function.Surjective fI := fun ⟨y, hy⟩ => by
                rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
                exact ⟨i, Subtype.ext hi⟩
              have hφ : StrictMono.orderIsoOfSurjective fI hσ_inc hsurj = I.orderIsoOfFin hIcard :=
                Subsingleton.elim _ _
              intro i
              exact (congrArg (fun (e : Fin a ≃o I) => (e i).1) hφ).symm
            have hIc_card : Iᶜ.card = m - a := by
              rw [Finset.card_compl, Fintype.card_fin, hIcard]; omega
            have hmemIc : ∀ j : Fin (m - a), Fin.cast hma.symm (σ ⟨j.1 + a, by omega⟩) ∈ Iᶜ := by
              intro j
              rw [Finset.mem_compl]
              simp only [I, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro i hi
              have := congrArg Fin.val (σ.injective (Fin.cast_injective hma.symm hi))
              simp at this; omega
            let σ' : Equiv.Perm (Fin (m - a)) :=
              Equiv.ofBijective
                (fun j => (Iᶜ.orderIsoOfFin hIc_card).symm
                  ⟨Fin.cast hma.symm (σ ⟨j.1 + a, by omega⟩), hmemIc j⟩)
                ((Finite.injective_iff_bijective).mp fun x y hxy => by
                  have h1 := (Iᶜ.orderIsoOfFin hIc_card).symm.injective hxy
                  have h2 := σ.injective (Fin.cast_injective hma.symm (congrArg Subtype.val h1))
                  have h3 := congrArg Fin.val h2
                  exact Fin.ext (by simp at h3; omega))
            have hσ'S' : descentSet σ' ⊆ S' := by
              intro k hk
              simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              have hlt_fin : σ' ⟨k.1 + 1, by omega⟩ < σ' ⟨k.1, by omega⟩ := hk
              have hlt_val := (Iᶜ.orderIsoOfFin hIc_card).strictMono hlt_fin
              simp only [σ', Equiv.ofBijective_apply, OrderIso.apply_symm_apply] at hlt_val
              have hmemS : shift k ∈ S := hσS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hlt' : (σ ⟨k.1 + 1 + a, by omega⟩ : ℕ) < (σ ⟨k.1 + a, by omega⟩ : ℕ) := hlt_val
                have heq1 : (⟨(shift k).1 + 1, by omega⟩ : Fin m) = ⟨k.1 + 1 + a, by omega⟩ :=
                  Fin.ext (by simp only [hshift]; omega)
                have heq2 : (⟨(shift k).1, by omega⟩ : Fin m) = ⟨k.1 + a, by omega⟩ :=
                  Fin.ext (by simp only [hshift])
                rw [heq1, heq2]; exact hlt'⟩)
              rcases Finset.mem_insert.mp hmemS with hcut | hmap
              · have hval := congrArg Fin.val hcut
                rw [hshift, haCut] at hval; omega
              · rcases Finset.mem_map.mp hmap with ⟨k', hk', hEq⟩
                exact shift.injective hEq ▸ hk'
            refine ⟨⟨σ', I⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_powersetCard]
              exact ⟨hσ'S', Finset.subset_univ _, hIcard⟩
            · ext k
              dsimp only [glue, Equiv.ofBijective_apply]
              split_ifs with hk
              · rw [hI_eq ⟨k.1, hk⟩]; simp
              · simp [σ', Nat.sub_add_cancel (by omega : a ≤ k.1)]
          · rintro ⟨σ', I⟩ hx
            have hI : I.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).2).2
            simp only [hI, ↓reduceDIte]
            have hcast_eq : ∀ (k : ℕ) (hk : k = m) (F : (Fin k → ℝ) → QubitOp n),
                simplexInt k F t = simplexInt m (fun τs => F (τs ∘ Fin.cast hk)) t := by
              intro k hk; subst hk; intro F; rfl
            rw [hcast_eq (a + (m - a)) hma]
            congr 1
            funext τs
            rw [permProd, permProd]
            have hlist : (List.ofFn fun k : Fin m => A (τs (glue σ' I hI k))) =
                (List.ofFn fun i : Fin a =>
                  A ((τs ∘ Fin.cast hma) (I.orderIsoOfFin hI i).1)) ++
                (List.ofFn fun j : Fin (m - a) =>
                  A ((τs ∘ Fin.cast hma)
                    (Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega)
                      (σ' j)).1)) := by
              refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
              simp only [List.getElem_ofFn, List.getElem_append]
              by_cases hlt : idx < a
              · simp [hlt, glue, Function.comp_apply]
              · simp [hlt, glue, Function.comp_apply]
            rw [hlist, List.prod_append]
      rw [Finset.sum_congr rfl hterm]
      -- Partition `powersetCard (r + 1)` by the minimum element `a - 1 ∈ {0, …, m - 2}`
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        constructor
        · rintro ⟨a, ⟨_, _⟩, hScard, _, _⟩; exact hScard
        · intro hScard
          have hne : S.Nonempty := Finset.card_pos.mp (by omega)
          refine ⟨(S.min' hne).1 + 1, ⟨by omega, by have := (S.min' hne).2; omega⟩,
            hScard, hne, by omega⟩
      · intro a₁ _ a₂ _ hne
        refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
        rw [Finset.mem_filter] at h1 h2
        rcases h1.2 with ⟨hne1, hmin1⟩
        rcases h2.2 with ⟨hne2, hmin2⟩
        have hmin_eq : S.min' hne1 = S.min' hne2 := rfl
        have : a₁ - 1 = a₂ - 1 := by rw [← hmin1, ← hmin2, hmin_eq]
        have ha1 : 1 ≤ a₁ := (Finset.mem_Icc.mp ‹a₁ ∈ Finset.Icc 1 (m - 1)›).1
        have ha2 : 1 ≤ a₂ := (Finset.mem_Icc.mp ‹a₂ ∈ Finset.Icc 1 (m - 1)›).1
        exact hne (by omega)

/-- Elementary Beta binomial sum identity:
`∑_{j=0}^k (-1)^j * C(k, j) / (d + j + 1) = d! * k! / (d + k + 1)!`. -/
lemma beta_binom_sum_eq (d k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * (k.choose j : ℝ)) / ((d + j + 1 : ℕ) : ℝ) =
      ((d.factorial : ℝ) * (k.factorial : ℝ)) / (((d + k + 1).factorial : ℕ) : ℝ) := by
  induction k generalizing d with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, add_zero, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul]
    have hd : (d.factorial : ℝ) ≠ 0 := by positivity
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hd, hd1]
  | succ k ih =>
    have hsplit : ∑ j ∈ Finset.range (k + 2),
          ((-1 : ℝ) ^ j * ((k + 1).choose j : ℝ)) / ((d + j + 1 : ℕ) : ℝ) =
        (∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * (k.choose j : ℝ)) / ((d + j + 1 : ℕ) : ℝ)) -
        (∑ j ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ j * (k.choose j : ℝ)) / ((d + 1 + j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ' (fun j =>
        ((-1 : ℝ) ^ j * ((k + 1).choose j : ℝ)) / ((d + j + 1 : ℕ) : ℝ))]
      rw [Finset.sum_range_succ' (fun j =>
        ((-1 : ℝ) ^ j * (k.choose j : ℝ)) / ((d + j + 1 : ℕ) : ℝ))]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      have hmid : ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ)) / ((d + (j + 1) + 1 : ℕ) : ℝ) =
          (∑ j ∈ Finset.range k,
            ((-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ)) / ((d + (j + 1) + 1 : ℕ) : ℝ)) -
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ j * (k.choose j : ℝ)) / ((d + 1 + j + 1 : ℕ) : ℝ)) := by
        have hstep : ∀ j ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ)) / ((d + (j + 1) + 1 : ℕ) : ℝ) =
            ((-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ)) / ((d + (j + 1) + 1 : ℕ) : ℝ) -
            ((-1 : ℝ) ^ j * (k.choose j : ℝ)) / ((d + 1 + j + 1 : ℕ) : ℝ) := by
          intro j _
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, show d + (j + 1) + 1 = d + 1 + j + 1 by
            omega]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_range_succ]
        simp
      rw [hmid]
      ring
    rw [hsplit, ih d, ih (d + 1)]
    have hf1 : (((d + k + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hf2 : (((d + (k + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac1 : (((d + (k + 1) + 1).factorial : ℕ) : ℝ) =
        ((d + k + 2 : ℕ) : ℝ) * (((d + k + 1).factorial : ℕ) : ℝ) := by
      have : d + (k + 1) + 1 = (d + k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((d + 1 + k + 1).factorial : ℕ) : ℝ) =
        (((d + (k + 1) + 1).factorial : ℕ) : ℝ) := by
      congr 2; omega
    rw [hfac2, Nat.factorial_succ d, Nat.factorial_succ k]
    push_cast
    rw [hfac1] at hf2 ⊢
    field_simp [hf1, hf2]
    push_cast
    ring

/-- Descent-set inclusion sum:
`∑_{S ⊆ Fin m, D ⊆ S} (-1)^|S| / (|S| + 1) = (-1)^|D| / ((m + 1) * C(m, |D|))`. -/
lemma sum_superset_alt_inv {m : ℕ} (D : Finset (Fin m)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => D ⊆ S),
        ((-1 : ℝ) ^ S.card) / ((S.card + 1 : ℕ) : ℝ) =
      ((-1 : ℝ) ^ D.card) / (((m + 1 : ℕ) : ℝ) * ((m.choose D.card : ℕ) : ℝ)) := by
  have hd_le : D.card ≤ m := by
    have := Finset.card_le_univ D; rwa [Fintype.card_fin] at this
  have hcompl : Dᶜ.card = m - D.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => D ⊆ S),
        ((-1 : ℝ) ^ S.card) / ((S.card + 1 : ℕ) : ℝ) =
      ∑ T ∈ Dᶜ.powerset, ((-1 : ℝ) ^ (D.card + T.card)) / ((D.card + T.card + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun S _ => S \ D) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      intro x hx; rw [Finset.mem_sdiff] at hx; exact Finset.mem_compl.mpr hx.2
    · intro S₁ h₁ S₂ h₂ hEq
      rw [Finset.mem_filter] at h₁ h₂
      have h1 := Finset.union_sdiff_of_subset h₁.2
      have h2 := Finset.union_sdiff_of_subset h₂.2
      rw [← h1, ← h2, hEq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hdisj : Disjoint D T := Finset.disjoint_left.mpr fun x hxD hxT =>
        (Finset.mem_compl.mp (hT hxT)) hxD
      refine ⟨D ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      exact Finset.union_sdiff_cancel_left hdisj
    · intro S hS
      rw [Finset.mem_filter] at hS
      have hcard : S.card = D.card + (S \ D).card := by
        have := Finset.card_sdiff_add_card_eq_card hS.2; omega
      rw [hcard]
  rw [hbij]
  -- Group `T ∈ Dᶜ.powerset` by cardinality `j = T.card ∈ range (m - D.card + 1)`
  have hgroup : ∑ T ∈ Dᶜ.powerset,
        ((-1 : ℝ) ^ (D.card + T.card)) / ((D.card + T.card + 1 : ℕ) : ℝ) =
      (-1 : ℝ) ^ D.card *
        ∑ j ∈ Finset.range (m - D.card + 1),
          ((-1 : ℝ) ^ j * ((m - D.card).choose j : ℝ)) / ((D.card + j + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Dᶜ.powerset) (t := Finset.range (m - D.card + 1))
      (g := Finset.card) (fun T hT => Finset.mem_range.mpr (by
        have := Finset.card_le_card (Finset.mem_powerset.mp hT); omega))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∑ T ∈ Dᶜ.powerset.filter (fun T => T.card = j),
          ((-1 : ℝ) ^ (D.card + T.card)) / ((D.card + T.card + 1 : ℕ) : ℝ) =
        ∑ _T ∈ Dᶜ.powersetCard j,
          ((-1 : ℝ) ^ (D.card + j)) / ((D.card + j + 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr (by ext T; simp [Finset.mem_powersetCard]) fun T hT => ?_
      rw [(Finset.mem_powersetCard.mp hT).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, hcompl, nsmul_eq_mul, pow_add]
    ring
  rw [hgroup, beta_binom_sum_eq D.card (m - D.card)]
  have hch : m.choose D.card * D.card.factorial * (m - D.card).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hd_le
  have hchR : ((m.choose D.card : ℕ) : ℝ) * (D.card.factorial : ℝ) *
      ((m - D.card).factorial : ℝ) = (m.factorial : ℝ) := by exact_mod_cast hch
  have hadd : D.card + (m - D.card) + 1 = m + 1 := by omega
  rw [hadd, Nat.factorial_succ m, Nat.cast_mul]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hch_ne : ((m.choose D.card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hd_le).ne'
  field_simp [hm1, hmf, hch_ne]
  rw [← hchR]
  ring

/-- Intermediate word-product formula for the `q`-th Magnus term:
`Ω_q(t) = ∑_{σ ∈ S_q} ((-1)^{d_b(σ)} / (q * C(q - 1, d_b(σ)))) • simplexInt q (permProd A σ) t`. -/
lemma magnusTerm_eq_sum_permProd {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    magnusTerm A q t =
      ∑ σ : Equiv.Perm (Fin q),
        (((-1 : ℝ) ^ permDescents σ) /
          ((q : ℝ) * (((q - 1).choose (permDescents σ) : ℕ) : ℝ))) •
          simplexInt q (permProd A σ) t := by
  rw [magnusTerm_eq_log_dyson hA hq t]
  have hsub : ∀ r ∈ Finset.Icc 1 q,
      (((-1 : ℝ) ^ (r - 1)) / (r : ℝ)) •
        ((Dpoly A q t - 1) ^ r).coeff ⟨q, Nat.lt_succ_self q⟩ =
      ∑ S ∈ (Finset.univ : Finset (Fin (q - 1))).powersetCard (r - 1),
        (((-1 : ℝ) ^ S.card) / ((S.card + 1 : ℕ) : ℝ)) •
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => descentSet σ ⊆ S),
            simplexInt q (permProd A σ) t := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
    rw [dysonSubOne_pow_coeff hA t r hr1 q (Nat.lt_succ_self q) hq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSc : S.card = r - 1 := (Finset.mem_powersetCard.mp hS).2
    rw [hSc, Nat.sub_add_cancel hr1]
  rw [Finset.sum_congr rfl hsub]
  -- Re-assemble `∑_{r=1}^q ∑_{S : |S| = r - 1}` into `∑_{S : Finset (Fin (q - 1))}`
  have hall : (∑ r ∈ Finset.Icc 1 q,
      ∑ S ∈ (Finset.univ : Finset (Fin (q - 1))).powersetCard (r - 1),
        (((-1 : ℝ) ^ S.card) / ((S.card + 1 : ℕ) : ℝ)) •
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => descentSet σ ⊆ S),
            simplexInt q (permProd A σ) t) =
      ∑ S : Finset (Fin (q - 1)),
        (((-1 : ℝ) ^ S.card) / ((S.card + 1 : ℕ) : ℝ)) •
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => descentSet σ ⊆ S),
            simplexInt q (permProd A σ) t := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_univ, iff_true]
      have hle : S.card ≤ q - 1 := by
        have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
      exact ⟨S.card + 1, ⟨by omega, by omega⟩, by omega⟩
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
      have hc1 := (Finset.mem_powersetCard.mp h1).2
      have hc2 := (Finset.mem_powersetCard.mp h2).2
      have hr1 : 1 ≤ r₁ := (Finset.mem_Icc.mp ‹r₁ ∈ Finset.Icc 1 q›).1
      have hr2 : 1 ≤ r₂ := (Finset.mem_Icc.mp ‹r₂ ∈ Finset.Icc 1 q›).1
      exact hne (by omega)
  rw [hall]
  simp_rw [Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_smul, sum_superset_alt_inv (descentSet σ), card_descentSet,
    Nat.sub_add_cancel hq]

end ChenShuffleAndBeta

end Papers.arxiv_2404_02966
