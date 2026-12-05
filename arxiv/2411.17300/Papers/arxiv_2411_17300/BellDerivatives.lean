module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serdar Çite, Oğul Esen, "Locally Conformal
   Higher Order Lagrangian Dynamics", arXiv:2411.17300 (v1), https://arxiv.org/abs/2411.17300v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17300/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Combinatorial Conformal Derivative Tensors and Exponential Bell Polynomials
Formalizes Section 7 of Serdar Çite and Oğul Esen, *Locally Conformal Higher
Order Lagrangian Dynamics* (`arXiv:2411.17300v1`), under standard Lean axioms.

## Main declarations
- `partialCoord`, `partialCoordBlock`, `phiTensor`, `phiTensor_one`–`phiTensor_three`: conformal
  derivative tensors $\Phi_m$ (`\label{Phi}`, `\label{Phi-1}`–`\label{Phi-3}`).
- `expBellPoly`, `expBellPoly_succ`, `expBellPoly_eq_sum_counts`, `expBellPoly_one_one`–
  `expBellPoly_three_three`: partial Bell polynomials $B_{s,m}$.
- `indexedBellPoly`, `conformalBell`, `iteratedDeriv_exp_neg_comp`,
  `conformalBell_one`–`conformalBell_three`: contracted Bell operators $\mathcal{B}_s$, master
  derivative rule, Examples 7.4–7.6 (`\label{bell01}`, `\label{B-1}`–`\label{B-3}`).
## Source correspondence & errata
- Section 7, `arXiv:2411.17300v1`: `\label{Phi}`, `\label{Phi-1}`–
  `\label{Phi-3}`, `\label{B-1}`–`\label{B-3}`.
  Source discrepancies: None.
-/
@[expose] public section
namespace Papers.arxiv_2411_17300
open scoped BigOperators Topology
/-! ### Symmetry of Higher-Order Fréchet Derivatives and Coordinate Partial Derivatives -/
section PartialDerivatives
/-- Standard `i`-th coordinate basis vector in `Fin r → ℝ`. -/
def coordVec {r : ℕ} (i : Fin r) : Fin r → ℝ := Pi.single i 1
/-- Iterated coordinate partial derivative of `σ : (Fin r → ℝ) → ℝ` at `q` along `I`. -/
noncomputable def partialCoord {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ)
    (I : Fin m → Fin r) : ℝ := iteratedFDeriv ℝ m σ q (fun k ↦ coordVec (I k))
theorem partialCoord_def {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (I : Fin m → Fin r) :
    partialCoord σ q I = iteratedFDeriv ℝ m σ q (fun k ↦ coordVec (I k)) := rfl
@[simp] theorem partialCoord_zero {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ)
    (I : Fin 0 → Fin r) : partialCoord σ q I = σ q := by
  simp [partialCoord, iteratedFDeriv_zero_apply]
theorem partialCoord_one {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (i : Fin r) :
    partialCoord σ q ![i] = fderiv ℝ σ q (coordVec i) := by
  simp [partialCoord, iteratedFDeriv_one_apply]
theorem partialCoord_two {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (i j : Fin r) :
    partialCoord σ q ![i, j] = fderiv ℝ (fderiv ℝ σ) q (coordVec i) (coordVec j) := by
  simp [partialCoord, iteratedFDeriv_two_apply]
private lemma swap_zero_decomp {m : ℕ} (b : Fin (m + 2)) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    Equiv.swap (0 : Fin (m + 2)) b = Equiv.swap 1 b * Equiv.swap 0 1 * Equiv.swap 1 b := by
  have h10 : (1 : Fin (m + 2)) ≠ 0 := by simp
  ext i; dsimp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rcases eq_or_ne i 0 with rfl | hi0; · simp [Equiv.swap_apply_of_ne_of_ne h10.symm hb0.symm]
  rcases eq_or_ne i 1 with rfl | hi1
  · simp [Equiv.swap_apply_of_ne_of_ne h10 hb1.symm, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
  rcases eq_or_ne i b with rfl | hib; · simp [Equiv.swap_apply_of_ne_of_ne h10.symm hb0.symm]
  simp [Equiv.swap_apply_of_ne_of_ne hi0 hib, Equiv.swap_apply_of_ne_of_ne hi1 hib,
    Equiv.swap_apply_of_ne_of_ne hi0 hi1]
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : E → F} {x : E}
private theorem iteratedFDeriv_swap_zero_one (hf : ContDiffAt ℝ (n + 2) f x) (v : Fin (n + 2) → E) :
    iteratedFDeriv ℝ (n + 2) f x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (n + 2) f x v := by
  induction n generalizing f x with
  | zero => rw [show v ∘ Equiv.swap (0 : Fin 2) 1 = ![v 1, v 0] from by ext i; fin_cases i <;> rfl,
      (hf.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons,
      ← show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl]
  | succ n ih =>
    have hlast : (Equiv.swap (0 : Fin (n + 3)) 1) (Fin.last (n + 2)) = Fin.last (n + 2) :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hinit : Fin.init (v ∘ Equiv.swap (0 : Fin (n + 3)) 1) =
        Fin.init v ∘ Equiv.swap (0 : Fin (n + 2)) 1 := by
      ext i; dsimp only [Fin.init, Function.comp_apply]; rcases eq_or_ne i 0 with rfl | hi0; · rfl
      rcases eq_or_ne i 1 with rfl | hi1; · rfl
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi0 (Fin.ext (congrArg (@Fin.val (n + 3)) h)))
          (fun h ↦ hi1 (Fin.ext (congrArg (@Fin.val (n + 3)) h))),
        Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    let w := v (Fin.last (n + 2))
    have h1 : ContDiffAt ℝ (↑(n + 2) + 1) f x := by
      have : (↑(n + 1) + 2 : WithTop ℕ∞) = ↑(n + 2) + 1 := by norm_cast
      rwa [this] at hf
    have hclm : ∀ u, iteratedFDeriv ℝ (n + 2) (fun y ↦ fderiv ℝ f y) x u w =
        iteratedFDeriv ℝ (n + 2) (fun y ↦ fderiv ℝ f y w) x u := fun u ↦
      (congrFun (congrArg DFunLike.coe ((ContinuousLinearMap.apply ℝ F w).iteratedFDeriv_comp_left
        (h1.fderiv_right le_rfl) (i := n + 2) le_rfl)) u).symm
    rw [iteratedFDeriv_succ_apply_right (v ∘ Equiv.swap (0 : Fin (n + 3)) 1),
      iteratedFDeriv_succ_apply_right v, Function.comp_apply, hlast, hinit, hclm, hclm]
    exact ih ((ContinuousLinearMap.apply ℝ F w).contDiff.contDiffAt.comp x
      (h1.fderiv_right le_rfl)) (Fin.init v)
private theorem iteratedFDeriv_perm_tail (hf : ContDiffAt ℝ (n + 2) f x)
    (ρ : Equiv.Perm (Fin (n + 1)))
    (ih : ∀ {y : E}, ContDiffAt ℝ (n + 1) f y → ∀ w : Fin (n + 1) → E,
      iteratedFDeriv ℝ (n + 1) f y (w ∘ ρ) = iteratedFDeriv ℝ (n + 1) f y w)
    (v : Fin (n + 2) → E) : iteratedFDeriv ℝ (n + 2) f x (Fin.cons (v 0) (Fin.tail v ∘ ρ)) =
      iteratedFDeriv ℝ (n + 2) f x v := by
  have h1 : ContDiffAt ℝ (1 + ↑(n + 1)) f x := by
    have : (↑n + 2 : WithTop ℕ∞) = 1 + ↑(n + 1) := by norm_cast; omega
    rwa [this] at hf
  have hdiff := (h1.iteratedFDeriv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hne : (↑n + 2 : WithTop ℕ∞) ≠ (⊤ : ℕ∞) := by
    rw [← Nat.cast_two, ← Nat.cast_add]; exact WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _)
  have hfun : (fun y ↦ iteratedFDeriv ℝ (n + 1) f y (Fin.tail v ∘ ρ)) =ᶠ[𝓝 x]
      (fun y ↦ iteratedFDeriv ℝ (n + 1) f y (Fin.tail v)) := (hf.eventually hne).mono fun y hy ↦
    ih (hy.of_le (by exact_mod_cast Nat.le_succ (n + 1))) (Fin.tail v)
  rw [hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left']
  simp only [Fin.cons_zero, Fin.tail_cons]; rw [hfun.fderiv_eq]
/-- Higher-order Fréchet derivatives over `ℝ` are symmetric under arbitrary permutations. -/
theorem iteratedFDeriv_perm (hf : ContDiffAt ℝ n f x) (τ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x (v ∘ τ) = iteratedFDeriv ℝ n f x v := by
  induction n generalizing f x with
  | zero => exact congrArg _ (funext fun i ↦ Fin.elim0 i)
  | succ n ih =>
    rcases n with _ | n
    · refine congrArg _ (funext fun i ↦ ?_); fin_cases i
      exact congrArg v (Fin.ext (Nat.lt_one_iff.mp (τ 0).2))
    · have hswap_pos (a b : Fin (n + 2)) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (w : Fin (n + 2) → E) :
          iteratedFDeriv ℝ (n + 2) f x (w ∘ Equiv.swap a b) = iteratedFDeriv ℝ (n + 2) f x w := by
        let a' : Fin (n + 1) := ⟨a.1 - 1, by have := Fin.val_ne_of_ne ha0; omega⟩
        let b' : Fin (n + 1) := ⟨b.1 - 1, by have := Fin.val_ne_of_ne hb0; omega⟩
        have ha_s : a'.succ = a := Fin.ext (Nat.sub_add_cancel (Fin.pos_of_ne_zero ha0))
        have hb_s : b'.succ = b := Fin.ext (Nat.sub_add_cancel (Fin.pos_of_ne_zero hb0))
        have hcons : w ∘ Equiv.swap a b = Fin.cons (w 0) (Fin.tail w ∘ Equiv.swap a' b') := by
          ext i; refine Fin.cases (by simp [Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm])
            (fun j ↦ ?_) i
          simp only [Function.comp_apply, Fin.cons_succ, Fin.tail]
          rcases eq_or_ne j a' with rfl | hja; · simp [ha_s, hb_s]
          rcases eq_or_ne j b' with rfl | hjb; · simp [hb_s, ha_s]
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hja (Fin.succ_injective _ (h.trans ha_s.symm)))
              (fun h ↦ hjb (Fin.succ_injective _ (h.trans hb_s.symm))),
            Equiv.swap_apply_of_ne_of_ne hja hjb]
        rw [hcons]; exact iteratedFDeriv_perm_tail hf (Equiv.swap a' b') (fun hy u ↦ ih hy _ u) w
      have hswap (a b : Fin (n + 2)) (w : Fin (n + 2) → E) :
          iteratedFDeriv ℝ (n + 2) f x (w ∘ Equiv.swap a b) = iteratedFDeriv ℝ (n + 2) f x w := by
        have h0 (b : Fin (n + 2)) (w : Fin (n + 2) → E) :
            iteratedFDeriv ℝ (n + 2) f x (w ∘ Equiv.swap 0 b) = iteratedFDeriv ℝ (n + 2) f x w := by
          rcases eq_or_ne b 0 with rfl | hb0; · simp
          rcases eq_or_ne b 1 with rfl | hb1; · exact iteratedFDeriv_swap_zero_one hf w
          rw [swap_zero_decomp b hb0 hb1]; exact (hswap_pos 1 b (by simp) hb0 _).trans
            ((iteratedFDeriv_swap_zero_one hf _).trans (hswap_pos 1 b (by simp) hb0 w))
        rcases eq_or_ne a 0 with rfl | ha0; · exact h0 b w
        rcases eq_or_ne b 0 with rfl | hb0; · rw [Equiv.swap_comm]; exact h0 a w
        exact hswap_pos a b ha0 hb0 w
      change iteratedFDeriv ℝ (n + 2) f x (v ∘ τ) = iteratedFDeriv ℝ (n + 2) f x v
      induction τ using Equiv.Perm.swap_induction_on generalizing v with
      | one => simp
      | swap_mul τ' a b _ ihτ =>
        change iteratedFDeriv ℝ (n + 2) f x ((v ∘ Equiv.swap a b) ∘ τ') = _
        rw [ihτ (v ∘ Equiv.swap a b), hswap a b]
end
theorem partialCoord_perm {r m : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : Fin r → ℝ}
    (hσ : ContDiffAt ℝ m σ q) (τ : Equiv.Perm (Fin m)) (I : Fin m → Fin r) :
    partialCoord σ q (I ∘ τ) = partialCoord σ q I :=
  iteratedFDeriv_perm hσ τ (fun k ↦ coordVec (I k))
theorem partialCoord_two_comm {r : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : Fin r → ℝ}
    (hσ : ContDiffAt ℝ 2 σ q) (i j : Fin r) : partialCoord σ q ![i, j] = partialCoord σ q ![j, i] :=
  (partialCoord_perm hσ (Equiv.swap (0 : Fin 2) 1) ![i, j]).symm.trans
    (congrArg (partialCoord σ q) (by ext k; fin_cases k <;> rfl))
end PartialDerivatives
/-! ### Conformal Derivative Tensors $\Phi_m$ and Low-Order Examples -/
section PhiTensor
/-- Coordinate partial derivative of `σ` at `q` along the ordered indices in a block `S`. -/
noncomputable def partialCoordBlock {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ)
    (I : Fin m → Fin r) (S : Finset (Fin m)) : ℝ :=
  partialCoord σ q (fun k : Fin S.card ↦ I (S.orderEmbOfFin rfl k))
theorem partialCoordBlock_def {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (I : Fin m → Fin r)
    (S : Finset (Fin m)) : partialCoordBlock σ q I S =
      partialCoord σ q (fun k : Fin S.card ↦ I (S.orderEmbOfFin rfl k)) := rfl
private lemma partialCoord_congr {r m₁ m₂ : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ)
    (hm : m₁ = m₂) (I₁ : Fin m₁ → Fin r) (I₂ : Fin m₂ → Fin r)
    (hI : ∀ k : Fin m₁, I₁ k = I₂ ⟨k.1, hm ▸ k.2⟩) :
    partialCoord σ q I₁ = partialCoord σ q I₂ := by subst hm; rw [funext hI]
private lemma orderEmbOfFin_heq {α : Type*} [LinearOrder α] {S : Finset α} {n : ℕ}
    (hn : S.card = n) (k : Fin S.card) :
    S.orderEmbOfFin rfl k = S.orderEmbOfFin hn ⟨k.1, hn ▸ k.2⟩ := by subst hn; rfl
/-- Combinatorial partial derivative tensor $\Phi_m(\sigma, q, I)$. -/
noncomputable def phiTensor {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ)
    (I : Fin m → Fin r) : ℝ := ∑ p : Finpartition (Finset.univ : Finset (Fin m)),
  ((-1 : ℝ) ^ p.parts.card) * ∏ S ∈ p.parts, partialCoordBlock σ q I S
theorem phiTensor_def {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (I : Fin m → Fin r) :
    phiTensor σ q I = ∑ p : Finpartition (Finset.univ : Finset (Fin m)),
      ((-1 : ℝ) ^ p.parts.card) * ∏ S ∈ p.parts, partialCoordBlock σ q I S := rfl
@[simp] theorem phiTensor_zero {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (I : Fin 0 → Fin r) :
    phiTensor σ q I = 1 := by
  have huniv : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
  rw [phiTensor, huniv, Finset.univ_unique, Finset.sum_singleton]
  simp [show (default : Finpartition (⊥ : Finset (Fin 0))).parts = ∅ from rfl]
private lemma partialCoordBlock_singleton {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ)
    (I : Fin m → Fin r) (a : Fin m) : partialCoordBlock σ q I {a} = partialCoord σ q ![I a] := by
  refine partialCoord_congr σ q (Finset.card_singleton a) _ _ fun k ↦ ?_
  have hk : k.1 = 0 := Nat.lt_one_iff.mp (Finset.card_singleton a ▸ k.2)
  simp [Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({a} : Finset (Fin m)) rfl k), hk]
private lemma partialCoordBlock_pair {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ)
    (I : Fin m → Fin r) {a b : Fin m} (hab : a < b) :
    partialCoordBlock σ q I {a, b} = partialCoord σ q ![I a, I b] := by
  have hcard : ({a, b} : Finset (Fin m)).card = 2 := Finset.card_pair hab.ne
  let g : Fin 2 ↪o Fin m := OrderEmbedding.ofStrictMono ![a, b] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hg_app : ∀ u : Fin 2, g u = (![a, b] : Fin 2 → Fin m) u :=
    fun u ↦ congrFun (OrderEmbedding.coe_ofStrictMono _) u
  have hg : g = ({a, b} : Finset (Fin m)).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun k ↦ by fin_cases k <;> simp [hg_app]
  refine partialCoord_congr σ q hcard _ _ fun k ↦ ?_; rw [orderEmbOfFin_heq hcard, ← hg, hg_app]
  generalize (⟨k.1, hcard ▸ k.2⟩ : Fin 2) = j; fin_cases j <;> simp
section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
private lemma sum_finpartition_copy {U V : Finset α} (hUV : U = V) (f : Finpartition U → ℝ) :
    (∑ p : Finpartition U, f p) = ∑ q : Finpartition V, f (q.copy hUV.symm) := by subst hUV; rfl
private def fpInsertDisjointBlock {B V : Finset α} (hBV : Disjoint B V) (hB : B.Nonempty)
    (p : Finpartition V) : Finpartition (B ∪ V) :=
  p.extend (Finset.bot_eq_empty ▸ hB.ne_empty) hBV.symm (Finset.union_comm V B)
private def fpInsertSingleton {U : Finset α} {a : α} (ha : a ∉ U) (p : Finpartition U) :
    Finpartition (insert a U) := (fpInsertDisjointBlock (Finset.disjoint_singleton_left.mpr ha)
    (Finset.singleton_nonempty a) p).copy (Finset.singleton_union (x := a) (s := U))
private def fpInsertInBlock {U : Finset α} {a : α} (ha : a ∉ U) (p : Finpartition U)
    (T : Finset α) (hT : T ∈ p.parts) : Finpartition (insert a U) where
  parts := insert (insert a T) (p.parts.erase T)
  supIndep := Set.PairwiseDisjoint.supIndep fun _ hS₁ _ hS₂ h12 ↦ by
    rcases Finset.mem_insert.mp hS₁ with rfl | hS₁ <;>
      rcases Finset.mem_insert.mp hS₂ with rfl | hS₂
    · exact absurd rfl h12
    · obtain ⟨hne₂, hS₂⟩ := Finset.mem_erase.mp hS₂
      exact Finset.disjoint_insert_left.mpr ⟨fun h ↦ ha (p.le hS₂ h), p.disjoint hT hS₂ hne₂.symm⟩
    · obtain ⟨hne₁, hS₁⟩ := Finset.mem_erase.mp hS₁
      exact Finset.disjoint_insert_right.mpr ⟨fun h ↦ ha (p.le hS₁ h), p.disjoint hS₁ hT hne₁⟩
    · exact p.disjoint (Finset.mem_of_mem_erase hS₁) (Finset.mem_of_mem_erase hS₂) h12
  sup_parts := by
    ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun ⟨S, hS, hxS⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hS with rfl | ⟨_, hS⟩
      · exact (Finset.mem_insert.mp hxS).elim Or.inl (fun h ↦ Or.inr (p.le hT h))
      · exact Or.inr (p.le hS hxS)
    · rcases hx with hxa | hxU; · exact ⟨insert a T, Or.inl rfl, hxa ▸ Finset.mem_insert_self a T⟩
      obtain ⟨S, hS, hxS⟩ := Finset.mem_sup.mp (p.sup_parts.symm ▸ hxU)
      exact if hST : S = T then ⟨insert a T, Or.inl rfl, Finset.mem_insert_of_mem (hST ▸ hxS)⟩
        else ⟨S, Or.inr ⟨hST, hS⟩, hxS⟩
  bot_notMem h := (Finset.mem_insert.mp h).elim (fun h ↦ Finset.insert_ne_empty a T
    (Finset.bot_eq_empty ▸ h.symm)) (fun h ↦ p.bot_notMem (Finset.mem_of_mem_erase h))
private lemma avoid_parts_of_mem {V : Finset α} (q : Finpartition V) {B : Finset α}
    (hB : B ∈ q.parts) : (q.avoid B).parts = q.parts.erase B := by
  ext S; simp only [Finpartition.avoid, Finpartition.ofErase_parts, Finset.mem_erase]
  refine ⟨fun ⟨hne, hS⟩ ↦ ?_, fun ⟨hne, hS⟩ ↦ ⟨fun h ↦ q.bot_notMem (h ▸ hS),
      Finset.mem_image.mpr ⟨S, hS, (q.disjoint hS hB hne).sdiff_eq_left⟩⟩⟩
  obtain ⟨T, hT, hTB⟩ := Finset.mem_image.mp hS
  have hne' : T ≠ B := fun h ↦ by subst h; simp at hTB; exact absurd hTB.symm hne
  have hTB' : T \ B = T := (q.disjoint hT hB hne').sdiff_eq_left
  rw [hTB'] at hTB; exact ⟨fun h ↦ hne' (hTB.trans h), hTB ▸ hT⟩
private lemma sum_finpartition_insert {U : Finset α} {a : α} (ha : a ∉ U)
    (g : Finpartition (insert a U) → ℝ) :
    (∑ q : Finpartition (insert a U), g q) = (∑ p : Finpartition U, g (fpInsertSingleton ha p)) +
        ∑ p : Finpartition U, ∑ T ∈ p.parts.attach, g (fpInsertInBlock ha p T.1 T.2) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ ({a} : Finset α) ∈ q.parts),
    Finset.sum_sigma' Finset.univ (fun p : Finpartition U ↦ p.parts.attach)
      (fun p T ↦ g (fpInsertInBlock ha p T.1 T.2))]
  refine congrArg₂ (· + ·) (Finset.sum_bij (fun (p : Finpartition U) _ ↦ fpInsertSingleton ha p)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
      (fun p₁ _ p₂ _ h ↦ Finpartition.ext <| by
        have h1 := congrArg (Finset.erase · {a}) (congrArg Finpartition.parts h)
        change (insert {a} p₁.parts).erase {a} = (insert {a} p₂.parts).erase {a} at h1
        rwa [Finset.erase_insert fun hm ↦ ha (p₁.le hm (Finset.mem_singleton_self a)),
          Finset.erase_insert fun hm ↦ ha (p₂.le hm (Finset.mem_singleton_self a))] at h1)
      (fun q hq ↦ by
        have haq : {a} ∈ q.parts := (Finset.mem_filter.mp hq).2; refine ⟨(q.avoid {a}).copy (by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hx ↦ ⟨Or.inr hx, fun h ↦ ha (h ▸ hx)⟩⟩),
          Finset.mem_univ _, Finpartition.ext ?_⟩
        change insert {a} ((q.avoid {a}).copy _).parts = q.parts
        rw [Finpartition.copy_parts, avoid_parts_of_mem q haq, Finset.insert_erase haq])
      (fun _ _ ↦ rfl)).symm (Finset.sum_bij (fun (x : Σ p : Finpartition U, {T // T ∈ p.parts}) _ ↦
          fpInsertInBlock ha x.1 x.2.1 x.2.2)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [fpInsertInBlock, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        refine ⟨fun h ↦ ?_, fun _ hm ↦ ha (x.1.le hm (Finset.mem_singleton_self a))⟩
        obtain ⟨y, hy⟩ := x.1.nonempty_of_mem_parts x.2.2
        have hy1 : y ∈ insert a x.2.1 := Finset.mem_insert_of_mem hy
        rw [← h, Finset.mem_singleton] at hy1; exact ha (hy1 ▸ x.1.le x.2.2 hy)⟩)
      (fun ⟨p₁, T₁, hT₁⟩ _ ⟨p₂, T₂, hT₂⟩ _ h ↦ by
        have hp := congrArg Finpartition.parts h; dsimp only [fpInsertInBlock] at hp
        rcases Finset.mem_insert.mp (hp ▸ Finset.mem_insert_self (insert a T₁) _) with hins | her
        · have h1 := congrArg (Finset.erase · a) hins
          rw [Finset.erase_insert (fun hm ↦ ha (p₁.le hT₁ hm)),
            Finset.erase_insert (fun hm ↦ ha (p₂.le hT₂ hm))] at h1; subst h1
          have her_eq : p₁.parts.erase T₁ = p₂.parts.erase T₁ := by
            simpa only [Finset.erase_insert (fun hm ↦ ha (p₁.le (Finset.mem_of_mem_erase hm)
              (Finset.mem_insert_self a T₁))), Finset.erase_insert (fun hm ↦ ha (p₂.le
              (Finset.mem_of_mem_erase hm) (Finset.mem_insert_self a T₁)))] using
              congrArg (Finset.erase · (insert a T₁)) hp
          have hp_eq : p₁ = p₂ := Finpartition.ext <| by
            rw [← Finset.insert_erase hT₁, ← Finset.insert_erase hT₂, her_eq]
          subst hp_eq; rfl
        · exact absurd (p₂.le (Finset.mem_of_mem_erase her) (Finset.mem_insert_self a T₁)) ha)
      (fun q hq ↦ by
        have hS₀ : q.part a ∈ q.parts := q.part_mem.mpr (Finset.mem_insert_self a U)
        have haS₀ : a ∈ q.part a := q.mem_part (Finset.mem_insert_self a U)
        let T := (q.part a).erase a; have hTne : T.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact (Finset.mem_filter.mp hq).2 ((Finset.eq_singleton_iff_unique_mem.mpr ⟨haS₀,
            fun y hy ↦ by_contra fun hya ↦ Finset.notMem_empty y (hemp ▸ Finset.mem_erase.mpr
              ⟨hya, hy⟩)⟩) ▸ hS₀)
        have hU_eq : (insert a U \ q.part a) ∪ T = U := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, T]
          exact ⟨fun hx ↦ hx.elim (fun ⟨hx1, hx2⟩ ↦ hx1.resolve_left fun h ↦ hx2 (h ▸ haS₀))
            (fun ⟨hxa, hxB⟩ ↦ (Finset.mem_insert.mp (q.le hS₀ hxB)).resolve_left hxa), fun hxU ↦
            if hxB : x ∈ q.part a then Or.inr ⟨fun h ↦ ha (h ▸ hxU), hxB⟩
            else Or.inl ⟨Or.inr hxU, hxB⟩⟩
        let p₀ : Finpartition U := (q.avoid (q.part a)).extend
          (Finset.bot_eq_empty ▸ hTne.ne_empty) (Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
            (Finset.mem_sdiff.mp hx1).2 (Finset.mem_of_mem_erase hx2)) hU_eq
        have hp₀ : p₀.parts = insert T (q.parts.erase (q.part a)) := by
          change insert T (q.avoid (q.part a)).parts = _; rw [avoid_parts_of_mem q hS₀]
        have hTnot : T ∉ q.parts.erase (q.part a) := fun hm ↦ by
          obtain ⟨y, hy⟩ := hTne; exact Finset.disjoint_left.mp (q.disjoint
            (Finset.mem_of_mem_erase hm) hS₀ (Finset.ne_of_mem_erase hm)) hy
            (Finset.mem_of_mem_erase hy)
        refine ⟨⟨p₀, ⟨T, hp₀ ▸ Finset.mem_insert_self _ _⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, Finpartition.ext ?_⟩
        dsimp only [fpInsertInBlock]
        rw [hp₀, Finset.erase_insert hTnot, Finset.insert_erase haS₀, Finset.insert_erase hS₀])
      (fun _ _ ↦ rfl)).symm
private def snocToConsPerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases (Fin.last m) Fin.castSucc; invFun := Fin.lastCases 0 Fin.succ
  left_inv k := by refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp
  right_inv k := by refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
private lemma differentiableAt_partialCoord {r m : ℕ} {σ : (Fin r → ℝ) → ℝ} {x : Fin r → ℝ}
    (hσ : ContDiffAt ℝ (m + 1) σ x) (I : Fin m → Fin r) :
    DifferentiableAt ℝ (fun y ↦ partialCoord σ y I) x := by
  have h1 : ContDiffAt ℝ (1 + ↑m) σ x := by rwa [add_comm] at hσ
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Fin r → ℝ) ℝ
    (fun k ↦ coordVec (I k))).differentiableAt).comp x
    ((h1.iteratedFDeriv_right (m := 1) le_rfl).differentiableAt (by simp))
private lemma fderiv_partialCoord {r m : ℕ} {σ : (Fin r → ℝ) → ℝ} {x : Fin r → ℝ}
    (hσ : ContDiffAt ℝ (m + 1) σ x) (I : Fin m → Fin r) (i : Fin r) :
    fderiv ℝ (fun y ↦ partialCoord σ y I) x (coordVec i) = partialCoord σ x (Fin.snoc I i) := by
  have h1 : ContDiffAt ℝ (1 + ↑m) σ x := by rwa [add_comm] at hσ
  have hd := (h1.iteratedFDeriv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hstep : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ m σ y (fun k ↦ coordVec (I k))) x (coordVec i) =
      iteratedFDeriv ℝ (m + 1) σ x (Fin.cons (coordVec i) (fun k ↦ coordVec (I k))) := by
    rw [hd.iteratedFDeriv_succ_apply_left']; simp only [Fin.cons_zero, Fin.tail_cons]
  have hperm : (Fin.cons (coordVec i) (fun k ↦ coordVec (I k)) : Fin (m + 1) → Fin r → ℝ) =
      (fun k ↦ coordVec ((Fin.snoc I i : Fin (m + 1) → Fin r) k)) ∘ snocToConsPerm m := by
    funext k; refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [snocToConsPerm]
  change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ m σ y (fun k ↦ coordVec (I k))) x (coordVec i) = _
  rw [hstep, partialCoord, hperm, iteratedFDeriv_perm hσ]
private lemma partialCoordBlock_map_castSucc {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ)
    (I' : Fin (m + 1) → Fin r) (S : Finset (Fin m)) :
    partialCoordBlock σ x I' (S.map Fin.castSuccEmb) =
      partialCoordBlock σ x (I' ∘ Fin.castSucc) S := by
  have hcard : (S.map Fin.castSuccEmb).card = S.card := Finset.card_map _
  let g : Fin S.card ↪o Fin (m + 1) :=
    OrderEmbedding.ofStrictMono (fun k ↦ (S.orderEmbOfFin rfl k).castSucc)
      fun a b hab ↦ Fin.castSucc_lt_castSucc_iff.mpr ((S.orderEmbOfFin rfl).strictMono hab)
  have hg : g = (S.map Fin.castSuccEmb).orderEmbOfFin hcard := Finset.orderEmbOfFin_unique' hcard
    fun k ↦ Finset.mem_map.mpr ⟨S.orderEmbOfFin rfl k, Finset.orderEmbOfFin_mem S rfl k, rfl⟩
  refine partialCoord_congr σ x hcard _ _ fun k ↦ ?_
  change I' ((S.map Fin.castSuccEmb).orderEmbOfFin hcard ⟨k.1, hcard ▸ k.2⟩) = _; rw [← hg]; rfl
private lemma partialCoordBlock_insert_last {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ)
    (I : Fin m → Fin r) (i : Fin r) (T : Finset (Fin m)) :
    partialCoordBlock σ x (Fin.snoc I i) (insert (Fin.last m) (T.map Fin.castSuccEmb)) =
      partialCoord σ x (Fin.snoc (fun k : Fin T.card ↦ I (T.orderEmbOfFin rfl k)) i) := by
  have hnot : Fin.last m ∉ T.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun u _ h ↦ Fin.castSucc_ne_last u h
  have hcard : (insert (Fin.last m) (T.map Fin.castSuccEmb)).card = T.card + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  let f : Fin (T.card + 1) → Fin (m + 1) :=
    Fin.snoc (fun k : Fin T.card ↦ (T.orderEmbOfFin rfl k).castSucc) (Fin.last m)
  let g : Fin (T.card + 1) ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono f fun a b ↦ by
    revert b; refine Fin.lastCases (fun b hab ↦ False.elim (Fin.not_lt.mpr (Fin.le_last b) hab))
      (fun a' b ↦ Fin.lastCases (fun _ ↦ by simp [f]) (fun b' hab ↦ ?_) b) a
    simp only [f, Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff] at hab ⊢
    exact (T.orderEmbOfFin rfl).strictMono hab
  have hg_app : ∀ u, g u = f u := fun u ↦ congrFun (OrderEmbedding.coe_ofStrictMono _) u
  have hg : g = (insert (Fin.last m) (T.map Fin.castSuccEmb)).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun k ↦ Fin.lastCases (by simp [f, hg_app])
      (fun k' ↦ Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨T.orderEmbOfFin rfl k', Finset.orderEmbOfFin_mem T rfl k', by simp [f, hg_app]⟩)) k
  refine partialCoord_congr σ x hcard _ _ fun k ↦ ?_; rw [orderEmbOfFin_heq hcard, ← hg, hg_app]
  generalize (⟨k.1, hcard ▸ k.2⟩ : Fin (T.card + 1)) = j
  refine Fin.lastCases ?_ (fun k' ↦ ?_) j <;> simp [f]
private lemma fderiv_partialCoordBlock {r m : ℕ} {σ : (Fin r → ℝ) → ℝ} {x : Fin r → ℝ}
    (hσ : ContDiffAt ℝ (m + 1) σ x) (I : Fin m → Fin r) (S : Finset (Fin m)) (i : Fin r) :
    fderiv ℝ (fun y ↦ partialCoordBlock σ y I S) x (coordVec i) =
      partialCoordBlock σ x (Fin.snoc I i) (insert (Fin.last m) (S.map Fin.castSuccEmb)) := by
  rw [partialCoordBlock_insert_last]; simp_rw [partialCoordBlock_def]; exact fderiv_partialCoord
    (hσ.of_le (by exact_mod_cast Nat.add_le_add_right (by simpa using S.card_le_univ) 1)) _ i
private lemma hasFDerivAt_finset_prod {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → E → ℝ} {x : E}
    {f' : ι → E →L[ℝ] ℝ} (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, f i y) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a s ha ih =>
    have hmul :=
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [add_comm] at hmul; simp only [Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    convert hmul using 2; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := fun h ↦ ha (h ▸ hi); rw [Finset.erase_insert_of_ne hne.symm,
      Finset.prod_insert fun h ↦ ha (Finset.mem_of_mem_erase h), mul_smul]
private def mapFinsetEmb (f : α ↪ β) : Finset α ↪ Finset β := ⟨Finset.map f, Finset.map_injective f⟩
private def mapEmbFP (f : α ↪ β) {U : Finset α} (p : Finpartition U) : Finpartition (U.map f) where
  parts := p.parts.map (mapFinsetEmb f)
  supIndep := Set.PairwiseDisjoint.supIndep fun _ hS₁ _ hS₂ h12 ↦ by
    obtain ⟨_, hT₁, rfl⟩ := Finset.mem_map.mp hS₁; obtain ⟨_, hT₂, rfl⟩ := Finset.mem_map.mp hS₂
    exact (Finset.disjoint_map f).mpr (p.disjoint hT₁ hT₂ fun h ↦ h12 (congrArg _ h))
  sup_parts := by
    ext x; dsimp only [mapFinsetEmb]; simp only [Finset.mem_sup, id_eq]
    refine ⟨fun ⟨S, hS, hxS⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_map.mp hS; obtain ⟨u, hu, hfu⟩ := Finset.mem_map.mp hxS
      exact Finset.mem_map.mpr ⟨u, p.le hT hu, hfu⟩
    · obtain ⟨u, hu, hfu⟩ := Finset.mem_map.mp hx; obtain ⟨T, hT, huT⟩ := p.exists_mem hu
      exact ⟨T.map f, Finset.mem_map.mpr ⟨T, hT, rfl⟩, Finset.mem_map.mpr ⟨u, huT, hfu⟩⟩
  bot_notMem h := by
    obtain ⟨T, hT, hemp⟩ := Finset.mem_map.mp h
    have hT0 : T = ⊥ := Finset.eq_empty_of_forall_notMem fun u hu ↦ Finset.notMem_empty (f u) (by
        have hm : f u ∈ (mapFinsetEmb f) T := Finset.mem_map_of_mem f hu; rwa [hemp] at hm)
    exact p.bot_notMem (hT0 ▸ hT)
private noncomputable def preimageEmbFP (f : α ↪ β) {U : Finset α} (q : Finpartition (U.map f)) :
    Finpartition U where
  parts := q.parts.image fun S ↦ S.preimage f f.injective.injOn
  supIndep := Set.PairwiseDisjoint.supIndep fun _ hT₁ _ hT₂ h12 ↦ by
    obtain ⟨_, hS₁, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨_, hS₂, rfl⟩ := Finset.mem_image.mp hT₂
    exact Finset.disjoint_left.mpr fun u hu1 hu2 ↦ Finset.disjoint_left.mp
      (q.disjoint hS₁ hS₂ (fun h ↦ h12 (by subst h; rfl)))
      (Finset.mem_preimage.mp hu1) (Finset.mem_preimage.mp hu2)
  sup_parts := by
    ext u; simp only [Finset.mem_sup, id_eq, Finset.mem_image]
    refine ⟨fun ⟨_, ⟨S, hS, rfl⟩, huS⟩ ↦ ?_, fun huU ↦ ?_⟩
    · obtain ⟨v, hvU, hfv⟩ := Finset.mem_map.mp (q.le hS (Finset.mem_preimage.mp huS))
      exact f.injective hfv ▸ hvU
    · obtain ⟨S, hS, huS⟩ := Finset.mem_sup.mp (q.sup_parts.symm ▸ Finset.mem_map.mpr ⟨u, huU, rfl⟩)
      exact ⟨_, ⟨S, hS, rfl⟩, Finset.mem_preimage.mpr huS⟩
  bot_notMem h := by
    obtain ⟨S, hS, hemp⟩ := Finset.mem_image.mp h; apply q.bot_notMem; convert hS using 1
    ext z; refine ⟨fun hz ↦ absurd hz (Finset.notMem_empty z), fun hzS ↦ ?_⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (q.le hS hzS)
    have hm : u ∈ S.preimage f f.injective.injOn := Finset.mem_preimage.mpr hzS
    rw [hemp] at hm; exact absurd hm (Finset.notMem_empty u)
private lemma mapEmbFP_preimage (f : α ↪ β) {U : Finset α} (q : Finpartition (U.map f)) :
    mapEmbFP f (preimageEmbFP f q) = q := by
  have hback : ∀ S' ∈ q.parts, (S'.preimage f f.injective.injOn).map f = S' := fun S' hS' ↦ by
    ext z; simp only [Finset.mem_map]
    refine ⟨fun ⟨u, hu, he⟩ ↦ he ▸ Finset.mem_preimage.mp hu, fun hzS ↦ ?_⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (q.le hS' hzS)
    exact ⟨u, Finset.mem_preimage.mpr hzS, rfl⟩
  refine Finpartition.ext ?_; ext S
  dsimp only [mapEmbFP, preimageEmbFP, mapFinsetEmb, Function.Embedding.coeFn_mk]
  refine ⟨fun hS ↦ ?_,
    fun hS ↦ Finset.mem_map.mpr ⟨_, Finset.mem_image.mpr ⟨S, hS, rfl⟩, hback S hS⟩⟩
  obtain ⟨_, hS'm, rfl⟩ := Finset.mem_map.mp hS; obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp hS'm
  change (S'.preimage f f.injective.injOn).map f ∈ q.parts; rwa [hback S' hS']
private lemma sum_mapEmbFP (f : α ↪ β) {U : Finset α} (h : Finpartition (U.map f) → ℝ) :
    (∑ q : Finpartition (U.map f), h q) = ∑ p : Finpartition U, h (mapEmbFP f p) :=
  (Finset.sum_bij (fun (p : Finpartition U) _ ↦ mapEmbFP f p) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Finpartition.ext
      (Finset.map_injective (mapFinsetEmb f) (congrArg Finpartition.parts heq)))
    (fun q _ ↦ ⟨preimageEmbFP f q, Finset.mem_univ _, mapEmbFP_preimage f q⟩) (fun _ _ ↦ rfl)).symm
private lemma finpartition_eq_of_parts {U : Finset α} {p : Finpartition U}
    {parts : Finset (Finset α)} (hsub : ∀ S ∈ parts, S ∈ p.parts) (hsup : parts.sup id = U) :
    p.parts = parts := by
  ext S; refine ⟨fun hS ↦ ?_, hsub S⟩; obtain ⟨x, hx⟩ := p.nonempty_of_mem_parts hS
  obtain ⟨T, hT, hxT⟩ := Finset.mem_sup.mp (hsup.symm ▸ p.le hS hx)
  rwa [p.eq_of_mem_parts hS (hsub T hT) hx hxT]
end
private noncomputable def phiTerm {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ)
    (I' : Fin (m + 1) → Fin r)
    (q : Finpartition (insert (Fin.last m) ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb))) :
    ℝ := ((-1 : ℝ) ^ q.parts.card) * ∏ S ∈ q.parts, partialCoordBlock σ x I' S
private lemma prod_partialCoordBlock_map {r m : ℕ} (σ : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ)
    (I : Fin m → Fin r) (i : Fin r) (U : Finset (Finset (Fin m))) :
    (∏ S ∈ U.map (mapFinsetEmb Fin.castSuccEmb), partialCoordBlock σ x (Fin.snoc I i) S) =
      ∏ T ∈ U, partialCoordBlock σ x I T := by
  rw [Finset.prod_map]; refine Finset.prod_congr rfl fun T _ ↦ ?_
  dsimp only [mapFinsetEmb, Function.Embedding.coeFn_mk]; rw [partialCoordBlock_map_castSucc]
  exact congrArg (fun J ↦ partialCoordBlock σ x J T) (funext fun u ↦ by simp)
/-- Inductive recurrence for $\Phi_{m+1}$ in terms of $\Phi_m$ and its coordinate partials. -/
theorem phiTensor_snoc {r m : ℕ} {σ : (Fin r → ℝ) → ℝ} {x : Fin r → ℝ}
    (hσ : ContDiffAt ℝ (m + 1) σ x) (I : Fin m → Fin r) (i : Fin r) :
    phiTensor σ x (Fin.snoc I i) = fderiv ℝ (fun y ↦ phiTensor σ y I) x (coordVec i) -
        partialCoord σ x ![i] * phiTensor σ x I := by
  have ha : Fin.last m ∉ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb) := by
    ext x; refine Fin.lastCases ?_ (fun u ↦ ?_) x <;> simp
  rw [phiTensor, sum_finpartition_copy huniv, sum_finpartition_insert ha,
    sum_mapEmbFP Fin.castSuccEmb, sum_mapEmbFP Fin.castSuccEmb]
  have hterm1 : (∑ p : Finpartition (Finset.univ : Finset (Fin m)),
      phiTerm σ x (Fin.snoc I i) (fpInsertSingleton ha (mapEmbFP Fin.castSuccEmb p))) =
      -(partialCoord σ x ![i] * phiTensor σ x I) := by
    rw [phiTensor, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hnot : ({Fin.last m} : Finset (Fin (m + 1))) ∉ (mapEmbFP Fin.castSuccEmb p).parts :=
      fun hm ↦ ha ((mapEmbFP Fin.castSuccEmb p).le hm (Finset.mem_singleton_self _))
    dsimp only [phiTerm, fpInsertSingleton, fpInsertDisjointBlock]
    rw [Finpartition.copy_parts, Finpartition.extend_parts,
      Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot]
    dsimp only [mapEmbFP]; rw [prod_partialCoordBlock_map, partialCoordBlock_singleton,
      Fin.snoc_last, pow_succ, Finset.card_map]; ring
  have hterm2 : (∑ p : Finpartition (Finset.univ : Finset (Fin m)),
      ∑ T ∈ (mapEmbFP Fin.castSuccEmb p).parts.attach,
        phiTerm σ x (Fin.snoc I i) (fpInsertInBlock ha (mapEmbFP Fin.castSuccEmb p) T.1 T.2)) =
      fderiv ℝ (fun y ↦ phiTensor σ y I) x (coordVec i) := by
    let emb : Finset (Fin m) ↪ Finset (Fin (m + 1)) := mapFinsetEmb Fin.castSuccEmb
    have hfd_prod : ∀ p : Finpartition (Finset.univ : Finset (Fin m)),
        HasFDerivAt (fun y ↦ ∏ S ∈ p.parts, partialCoordBlock σ y I S)
          (∑ S ∈ p.parts, (∏ R ∈ p.parts.erase S, partialCoordBlock σ x I R) •
            fderiv ℝ (fun y ↦ partialCoordBlock σ y I S) x) x := fun p ↦
      hasFDerivAt_finset_prod fun S _ ↦ (differentiableAt_partialCoord (hσ.of_le
        (by exact_mod_cast Nat.add_le_add_right (by simpa using S.card_le_univ) 1)) _).hasFDerivAt
    simp_rw [phiTensor_def]
    rw [fderiv_fun_sum (fun p _ ↦ (hfd_prod p).differentiableAt.const_mul _), sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fderiv_const_mul (hfd_prod p).differentiableAt, smul_apply, smul_eq_mul,
      (hfd_prod p).fderiv, sum_apply, Finset.mul_sum,
      ← (Finset.sum_bij (fun (T : {T // T ∈ p.parts}) _ ↦
          (⟨emb T.1, Finset.mem_map.mpr ⟨T.1, T.2, rfl⟩⟩ :
            {S // S ∈ (mapEmbFP Fin.castSuccEmb p).parts})) (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (emb.injective (congrArg Subtype.val h)))
        (fun S _ ↦ let ⟨T, hT, hTS⟩ := Finset.mem_map.mp S.2
          ⟨⟨T, hT⟩, Finset.mem_attach _ _, Subtype.ext hTS⟩) (fun _ _ ↦ rfl)),
      ← Finset.sum_attach p.parts (fun T ↦ (-1) ^ p.parts.card * ((∏ R ∈ p.parts.erase T,
        partialCoordBlock σ x I R) • fderiv ℝ (fun y ↦ partialCoordBlock σ y I T) x) (coordVec i))]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hS : emb T.1 ∈ (mapEmbFP Fin.castSuccEmb p).parts := Finset.mem_map.mpr ⟨T.1, T.2, rfl⟩
    have hnot : insert (Fin.last m) (emb T.1) ∉
        (mapEmbFP Fin.castSuccEmb p).parts.erase (emb T.1) :=
      fun hm ↦ ha ((mapEmbFP Fin.castSuccEmb p).le
        (Finset.mem_of_mem_erase hm) (Finset.mem_insert_self _ _))
    have herase_map : (p.parts.map emb).erase (emb T.1) = (p.parts.erase T.1).map emb := by
      ext S; simp only [emb, mapFinsetEmb, Finset.mem_erase, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hne, U, hU, hUS⟩ ↦ ⟨U, ⟨fun h ↦ hne (hUS.symm.trans (congrArg _ h)), hU⟩, hUS⟩,
        fun ⟨U, ⟨hne, hU⟩, hUS⟩ ↦ ⟨fun h ↦ hne (Finset.map_injective _ (hUS.trans h)), U, hU, hUS⟩⟩
    dsimp only [phiTerm, fpInsertInBlock]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hS,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hS⟩), Finset.prod_insert hnot]
    dsimp only [mapEmbFP]; rw [herase_map, prod_partialCoordBlock_map, Finset.card_map, smul_apply,
      smul_eq_mul]; dsimp only [emb, mapFinsetEmb, Function.Embedding.coeFn_mk]
    rw [fderiv_partialCoordBlock hσ I T.1 i]; ring
  simp only [phiTerm, Finpartition.copy_parts] at hterm1 hterm2 ⊢; rw [hterm1, hterm2]; ring
/-- First-order conformal derivative tensor. -/
theorem phiTensor_one {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (i : Fin r) :
    phiTensor σ q ![i] = -partialCoord σ q ![i] := by
  let pTop : Finpartition (Finset.univ : Finset (Fin 1)) := ⟨{{0}}, by decide, by decide, by decide⟩
  have hall : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) = {pTop} := by
    ext p; obtain ⟨S₀, hS₀, h0S₀⟩ := p.exists_mem (Finset.mem_univ (0 : Fin 1))
    have hS₀eq : S₀ = {0} := by ext y; fin_cases y; simp [h0S₀]
    simp [Finpartition.ext_iff, finpartition_eq_of_parts
      (by rintro U hU; rw [Finset.mem_singleton.mp hU]; exact hS₀eq ▸ hS₀) (by decide), pTop]
  rw [phiTensor, hall, Finset.sum_singleton]; dsimp only [pTop]
  rw [Finset.card_singleton, Finset.prod_singleton, partialCoordBlock_singleton]; simp
/-- Second-order conformal derivative tensor. -/
theorem phiTensor_two {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (i j : Fin r) :
    phiTensor σ q ![i, j] =
      partialCoord σ q ![i] * partialCoord σ q ![j] - partialCoord σ q ![i, j] := by
  let pBot : Finpartition (Finset.univ : Finset (Fin 2)) :=
    ⟨{{0}, {1}}, by decide, by decide, by decide⟩
  let pTop : Finpartition (Finset.univ : Finset (Fin 2)) :=
    ⟨{{0, 1}}, by decide, by decide, by decide⟩
  have hall : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) =
      {pBot, pTop} := by
    ext p; obtain ⟨S₀, hS₀, h0S₀⟩ := p.exists_mem (Finset.mem_univ (0 : Fin 2))
    by_cases h1S₀ : (1 : Fin 2) ∈ S₀
    · have hS₀eq : S₀ = {0, 1} := by ext x; fin_cases x <;> simp [h0S₀, h1S₀]
      simp [Finpartition.ext_iff, finpartition_eq_of_parts
        (by rintro U hU; rw [Finset.mem_singleton.mp hU]; exact hS₀eq ▸ hS₀) (by decide), pTop]
    · have hS₀eq : S₀ = {0} := by ext x; fin_cases x <;> simp [h0S₀, h1S₀]
      obtain ⟨S₁, hS₁, h1S₁⟩ := p.exists_mem (Finset.mem_univ (1 : Fin 2))
      have h0notS₁ : (0 : Fin 2) ∉ S₁ := fun h0 ↦ by
        have heq := p.eq_of_mem_parts hS₀ hS₁ h0S₀ h0; rw [hS₀eq] at heq; simp [← heq] at h1S₁
      have hS₁eq : S₁ = {1} := by ext x; fin_cases x <;> simp [h0notS₁, h1S₁]
      have hp_eq : p = pBot := Finpartition.ext (finpartition_eq_of_parts (parts := {{0}, {1}})
        (by rintro U hU; rcases Finset.mem_insert.mp hU with rfl | hU'
            exacts [hS₀eq ▸ hS₀, by rw [Finset.mem_singleton.mp hU']; exact hS₁eq ▸ hS₁])
        (by decide)); simp [hp_eq]
  rw [phiTensor, hall, Finset.sum_pair (by decide)]; dsimp only [pBot, pTop]
  rw [Finset.card_pair (by decide), Finset.prod_pair (by decide), Finset.card_singleton,
    Finset.prod_singleton, partialCoordBlock_singleton, partialCoordBlock_singleton,
    partialCoordBlock_pair _ _ _ (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
/-- Third-order conformal derivative tensor. -/
theorem phiTensor_three {r : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : Fin r → ℝ}
    (hσ : ContDiffAt ℝ 3 σ q) (i j k : Fin r) : phiTensor σ q ![i, j, k] =
      -partialCoord σ q ![i] * partialCoord σ q ![j] * partialCoord σ q ![k] +
        partialCoord σ q ![i] * partialCoord σ q ![j, k] +
        partialCoord σ q ![j] * partialCoord σ q ![k, i] +
        partialCoord σ q ![k] * partialCoord σ q ![i, j] - partialCoord σ q ![i, j, k] := by
  have hsnoc : (![i, j, k] : Fin 3 → Fin r) = Fin.snoc ![i, j] k := by ext u; fin_cases u <;> rfl
  have hfd := ((differentiableAt_partialCoord (hσ.of_le (by decide)) ![i]).hasFDerivAt.mul
    (differentiableAt_partialCoord (hσ.of_le (by decide)) ![j]).hasFDerivAt).sub
    (differentiableAt_partialCoord hσ ![i, j]).hasFDerivAt
  rw [hsnoc, phiTensor_snoc hσ ![i, j] k, show (fun y ↦ phiTensor σ y ![i, j]) =
        (((fun y ↦ partialCoord σ y ![i]) * fun y ↦ partialCoord σ y ![j]) -
          fun y ↦ partialCoord σ y ![i, j]) from funext fun y ↦ phiTensor_two σ y i j,
    hfd.fderiv, sub_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_partialCoord (hσ.of_le (by decide)) ![i] k,
    fderiv_partialCoord (hσ.of_le (by decide)) ![j] k, fderiv_partialCoord hσ ![i, j] k,
    show Fin.snoc ![i] k = ![i, k] from by ext u; fin_cases u <;> rfl,
    show Fin.snoc ![j] k = ![j, k] from by ext u; fin_cases u <;> rfl, hsnoc.symm,
    phiTensor_two σ q i j, partialCoord_two_comm (hσ.of_le (by decide)) i k]; ring
end PhiTensor
/-! ### Partial Exponential Bell Polynomials $B_{s,m}$ -/
section ExpBellPoly
/-- Partial exponential Bell polynomial $B_{s,m}(x)$. -/
noncomputable def expBellPoly (s m : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Finpartition (Finset.range s))).filter (fun p ↦ p.parts.card = m),
    ∏ S ∈ p.parts, x S.card
theorem expBellPoly_def (s m : ℕ) (x : ℕ → ℝ) :
    expBellPoly s m x = ∑ p ∈ (Finset.univ : Finset (Finpartition (Finset.range s))).filter
        (fun p ↦ p.parts.card = m), ∏ S ∈ p.parts, x S.card := rfl
@[simp] theorem expBellPoly_zero_zero (x : ℕ → ℝ) : expBellPoly 0 0 x = 1 := by
  have h : Finset.range 0 = ⊥ := rfl; rw [expBellPoly, h, Finset.univ_unique]
  simp [show (default : Finpartition (⊥ : Finset ℕ)).parts = ∅ from rfl]
@[simp] theorem expBellPoly_zero_succ (m : ℕ) (x : ℕ → ℝ) : expBellPoly 0 (m + 1) x = 0 := by
  have h : Finset.range 0 = ⊥ := rfl; rw [expBellPoly, h, Finset.univ_unique]
  simp [show (default : Finpartition (⊥ : Finset ℕ)).parts.card = 0 from rfl,
    Finset.filter_singleton]
@[simp] theorem expBellPoly_succ_zero (s : ℕ) (x : ℕ → ℝ) : expBellPoly (s + 1) 0 x = 0 := by
  rw [expBellPoly, Finset.sum_eq_zero]; intro p hp
  exact absurd (Finset.card_eq_zero.mp (Finset.mem_filter.mp hp).2)
    (p.parts_nonempty (by simp [Finset.bot_eq_empty])).ne_empty
theorem expBellPoly_eq_zero_of_lt {s m : ℕ} (hsm : s < m) (x : ℕ → ℝ) : expBellPoly s m x = 0 := by
  rw [expBellPoly, Finset.sum_eq_zero]; intro p hp
  have hle := p.card_parts_le_card; rw [Finset.card_range] at hle
  have := (Finset.mem_filter.mp hp).2; omega
section
variable {s m : ℕ}
private noncomputable def sdiffIso (A : Finset ℕ) (hA : A ⊆ Finset.range s) :
    Fin (s - A.card) ≃o ↥((Finset.range s) \ A) := ((Finset.range s) \ A).orderIsoOfFin
    (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA, Finset.card_range])
private noncomputable def sdiffEmb (A : Finset ℕ) (hA : A ⊆ Finset.range s) : ℕ ↪ ℕ where
  toFun j := if hj : j < s - A.card then (sdiffIso A hA ⟨j, hj⟩).1 else s + j
  inj' a b h := by
    dsimp only at h; split_ifs at h with ha hb hb
    · exact congrArg Fin.val ((sdiffIso A hA).injective (Subtype.ext h))
    · have := Finset.mem_range.mp (Finset.mem_sdiff.mp (sdiffIso A hA ⟨a, ha⟩).2).1; omega
    · have := Finset.mem_range.mp (Finset.mem_sdiff.mp (sdiffIso A hA ⟨b, hb⟩).2).1; omega
    · omega
private lemma sdiffEmb_range {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    (Finset.range (s - A.card)).map (sdiffEmb A hA) = (Finset.range s) \ A := by
  ext y; simp only [Finset.mem_map, Finset.mem_range]; refine ⟨fun ⟨j, hj, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst hy; change (if hj' : j < s - A.card then (sdiffIso A hA ⟨j, hj'⟩).1 else s + j) ∈ _
    simp only [hj, ↓reduceDIte]; exact (sdiffIso A hA ⟨j, hj⟩).2
  · let k := (sdiffIso A hA).symm ⟨y, hy⟩; refine ⟨k.1, k.2, ?_⟩
    change (if hj' : k.1 < s - A.card then (sdiffIso A hA ⟨k.1, hj'⟩).1 else s + k.1) = y
    simp only [k.2, ↓reduceDIte]
    exact congrArg Subtype.val ((sdiffIso A hA).apply_symm_apply ⟨y, hy⟩)
private lemma insert_union_sdiff {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    insert s A ∪ ((Finset.range s) \ A) = Finset.range (s + 1) := by
  ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_range]
  by_cases hyA : y ∈ A <;> [have := Finset.mem_range.mp (hA hyA); skip] <;> simp [hyA] <;> omega
private lemma insert_disjoint_sdiff {A : Finset ℕ} :
    Disjoint (insert s A) ((Finset.range s) \ A) := Finset.disjoint_insert_left.mpr
    ⟨fun hs ↦ by have := Finset.mem_range.mp (Finset.mem_sdiff.mp hs).1; omega,
      Finset.disjoint_sdiff⟩
private noncomputable def liftPartition {k : ℕ} (A : Finset ℕ) (hAsub : A ⊆ Finset.range s)
    (hAcard : A.card = k) (p : Finpartition (Finset.range (s - k))) :
    Finpartition (Finset.range (s + 1)) :=
  (fpInsertDisjointBlock insert_disjoint_sdiff (Finset.insert_nonempty s A)
    ((mapEmbFP (sdiffEmb A hAsub) (p.copy (by rw [← hAcard]))).copy
      (sdiffEmb_range hAsub))).copy (insert_union_sdiff hAsub)
private lemma liftPartition_notMem {k : ℕ} (A : Finset ℕ) (hAsub : A ⊆ Finset.range s)
    (hAcard : A.card = k) (p : Finpartition (Finset.range (s - k))) :
    insert s A ∉ p.parts.map (mapFinsetEmb (sdiffEmb A hAsub)) := fun hm ↦
  Finset.disjoint_left.mp (Finset.disjoint_of_subset_right
    (((mapEmbFP (sdiffEmb A hAsub) (p.copy (by rw [← hAcard]))).copy
      (sdiffEmb_range hAsub)).le hm) insert_disjoint_sdiff)
    (Finset.mem_insert_self s A) (Finset.mem_insert_self s A)
private lemma erase_part_sub (q : Finpartition (Finset.range (s + 1))) :
    (q.part s).erase s ⊆ Finset.range s := fun y hy ↦ by
  have hm := Finset.mem_erase.mp hy; have hlt := Finset.mem_range.mp (q.le
    (q.part_mem.mpr (Finset.mem_range.mpr (Nat.lt_succ_self s))) hm.2)
  exact Finset.mem_range.mpr (by have := hm.1; omega)
private lemma range_succ_sdiff_part (q : Finpartition (Finset.range (s + 1))) :
    Finset.range (s + 1) \ q.part s = Finset.range s \ (q.part s).erase s := by
  have hsB : s ∈ q.part s := q.mem_part (Finset.mem_range.mpr (Nat.lt_succ_self s))
  ext y; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_erase]
  exact ⟨fun ⟨hy1, hy2⟩ ↦ ⟨by have : y ≠ s := fun h ↦ hy2 (h ▸ hsB); omega, fun h ↦ hy2 h.2⟩,
    fun ⟨hy1, hy2⟩ ↦ ⟨by omega, fun hyB ↦ hy2 ⟨by omega, hyB⟩⟩⟩
private noncomputable def projPartition (q : Finpartition (Finset.range (s + 1))) :
    Finpartition (Finset.range (s - ((q.part s).erase s).card)) :=
  preimageEmbFP (sdiffEmb _ (erase_part_sub q)) ((q.avoid (q.part s)).copy
    ((range_succ_sdiff_part q).trans (sdiffEmb_range (erase_part_sub q)).symm))
end
/-- Standard binomial recurrence for $B_{s,m}(x)$. -/
theorem expBellPoly_succ (s m : ℕ) (x : ℕ → ℝ) :
    expBellPoly (s + 1) (m + 1) x = ∑ k ∈ Finset.range (s + 1),
        (Nat.choose s k : ℝ) * x (k + 1) * expBellPoly (s - k) m x := by
  let P (n k : ℕ) :=
    (Finset.univ : Finset (Finpartition (Finset.range n))).filter (fun p ↦ p.parts.card = k)
  change ∑ q ∈ P (s + 1) (m + 1), ∏ S ∈ q.parts, x S.card = ∑ k ∈ Finset.range (s + 1),
      (Nat.choose s k : ℝ) * x (k + 1) * ∑ p ∈ P (s - k) m, ∏ S ∈ p.parts, x S.card
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.range s).powerset)
        (g := fun q : Finpartition (Finset.range (s + 1)) ↦ (q.part s).erase s)
        (fun q _ ↦ Finset.mem_powerset.mpr (erase_part_sub q)),
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (s + 1)) (g := Finset.card)
        (fun A hA ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
          (by simpa using Finset.card_le_card (Finset.mem_powerset.mp hA))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfiber : ∀ A ∈ (Finset.range s).powerset.filter (fun A ↦ A.card = k),
      (∑ q ∈ (P (s + 1) (m + 1)).filter (fun q ↦ (q.part s).erase s = A),
        ∏ S ∈ q.parts, x S.card) = x (k + 1) * ∑ p ∈ P (s - k) m, ∏ S ∈ p.parts, x S.card := by
    intro A hA
    have hAsub : A ⊆ Finset.range s := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hAcard : A.card = k := (Finset.mem_filter.mp hA).2
    have hsA : s ∉ A := fun hsA ↦ by have := Finset.mem_range.mp (hAsub hsA); omega
    let emb : Finset ℕ ↪ Finset ℕ := mapFinsetEmb (sdiffEmb A hAsub)
    rw [Finset.mul_sum]; symm; refine Finset.sum_bij (fun p _ ↦ liftPartition A hAsub hAcard p)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (insert (insert s A) (p.parts.map emb)).card = m + 1
          rw [Finset.card_insert_of_notMem (liftPartition_notMem A hAsub hAcard p), Finset.card_map,
            (Finset.mem_filter.mp hp).2]⟩, by
        rw [Finpartition.part_eq_of_mem _ (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self s A), Finset.erase_insert hsA]⟩)
      (fun p₁ _ p₂ _ heq ↦ by
        have h1 : (insert (insert s A) (p₁.parts.map emb)).erase (insert s A) =
            (insert (insert s A) (p₂.parts.map emb)).erase (insert s A) :=
          congrArg (Finset.erase · (insert s A)) (congrArg Finpartition.parts heq)
        rw [Finset.erase_insert (liftPartition_notMem A hAsub hAcard p₁),
          Finset.erase_insert (liftPartition_notMem A hAsub hAcard p₂)] at h1
        exact Finpartition.ext (Finset.map_injective emb h1))
      (fun q hq ↦ by
        obtain ⟨hqP, hqA⟩ := Finset.mem_filter.mp hq
        have hs : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self s)
        have hmap : (projPartition q).parts.map (mapFinsetEmb (sdiffEmb _ (erase_part_sub q))) =
            q.parts.erase (q.part s) := by
          have h1 := congrArg Finpartition.parts (mapEmbFP_preimage (sdiffEmb _ (erase_part_sub q))
            ((q.avoid (q.part s)).copy ((range_succ_sdiff_part q).trans
              (sdiffEmb_range (erase_part_sub q)).symm)))
          rwa [Finpartition.copy_parts, avoid_parts_of_mem q (q.part_mem.mpr hs)] at h1
        refine ⟨(projPartition q).copy (by rw [hqA, hAcard]),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hc := congrArg Finset.card hmap
            have hpos := Finset.card_pos.mpr ⟨q.part s, q.part_mem.mpr hs⟩
            rw [Finset.card_map, Finset.card_erase_of_mem (q.part_mem.mpr hs),
              (Finset.mem_filter.mp hqP).2] at hc
            rw [Finpartition.copy_parts]; omega⟩, Finpartition.ext ?_⟩
        subst hqA; change insert (insert s ((q.part s).erase s))
          ((projPartition q).parts.map (mapFinsetEmb (sdiffEmb _ (erase_part_sub q)))) = q.parts
        rw [hmap, Finset.insert_erase (q.mem_part hs), Finset.insert_erase (q.part_mem.mpr hs)])
      (fun p _ ↦ by
        change x (k + 1) * ∏ S ∈ p.parts, x S.card =
          ∏ S ∈ insert (insert s A) (p.parts.map emb), x S.card
        rw [Finset.prod_insert (liftPartition_notMem A hAsub hAcard p),
          Finset.card_insert_of_notMem hsA, hAcard, Finset.prod_map]
        exact congrArg (x (k + 1) * ·)
          (Finset.prod_congr rfl fun T _ ↦ by simp [mapFinsetEmb]))
  rw [Finset.sum_congr rfl hfiber, ← Finset.powersetCard_eq_filter, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul, mul_assoc]
@[simp] theorem expBellPoly_one_one (x : ℕ → ℝ) : expBellPoly 1 1 x = x 1 := by
  rw [expBellPoly_succ, Finset.sum_range_one]; simp
@[simp] theorem expBellPoly_two_one (x : ℕ → ℝ) : expBellPoly 2 1 x = x 2 := by
  rw [expBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp
@[simp] theorem expBellPoly_two_two (x : ℕ → ℝ) : expBellPoly 2 2 x = (x 1) ^ 2 := by
  rw [expBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp [sq]
@[simp] theorem expBellPoly_three_one (x : ℕ → ℝ) : expBellPoly 3 1 x = x 3 := by
  rw [expBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp
@[simp] theorem expBellPoly_three_two (x : ℕ → ℝ) : expBellPoly 3 2 x = 3 * x 2 * x 1 := by
  rw [expBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; ring
@[simp] theorem expBellPoly_three_three (x : ℕ → ℝ) : expBellPoly 3 3 x = (x 1) ^ 3 := by
  rw [expBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; rw [expBellPoly_eq_zero_of_lt (by omega : 1 < 2)]; ring
/-- Block-size multiplicity vectors `(c_1, ..., c_s)` for partitions of `s` into `m` blocks. -/
def bellCountSet (s m : ℕ) : Finset (Fin s → ℕ) :=
  ((Finset.univ : Finset (Fin s → Fin (s + 1))).image (fun f k ↦ (f k).1)).filter
    (fun c ↦ (∑ k : Fin s, (k.1 + 1) * c k = s) ∧ ∑ k : Fin s, c k = m)
section
variable {s m : ℕ}
private lemma mem_bellCountSet_iff {c : Fin s → ℕ} :
    c ∈ bellCountSet s m ↔ (∑ k : Fin s, (k.1 + 1) * c k = s) ∧ ∑ k : Fin s, c k = m := by
  simp only [bellCountSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]; rintro ⟨hsum, _⟩; refine ⟨fun k ↦ ⟨c k, ?_⟩, rfl⟩
  have hle := Finset.single_le_sum (f := fun j : Fin s ↦ (j.1 + 1) * c j)
    (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  have hck : c k ≤ (k.1 + 1) * c k := Nat.le_mul_of_pos_left _ (Nat.succ_le_succ (Nat.zero_le _))
  omega
private noncomputable def mTerm (n : ℕ) (x : ℕ → ℝ) (c : Fin n → ℕ) : ℝ :=
  ((n.factorial : ℝ) / ∏ k : Fin n, ((c k).factorial : ℝ) * (((k.1 + 1).factorial : ℝ) ^ c k)) *
    ∏ k : Fin n, (x (k.1 + 1)) ^ c k
private def bellStep (c : Fin (s + 1) → ℕ) (idx : Fin (s + 1)) : Fin (s - idx.1) → ℕ :=
  fun j ↦ if j.1 = idx.1 then c idx - 1 else c ⟨j.1, by omega⟩
private def bellExt (idx : Fin (s + 1)) (c' : Fin (s - idx.1) → ℕ) : Fin (s + 1) → ℕ :=
  fun j ↦ (if hj : j.1 < s - idx.1 then c' ⟨j.1, hj⟩ else 0) + if j = idx then 1 else 0
private lemma sum_fin_dite_lt {n k : ℕ} (hkn : k ≤ n) (f : Fin k → ℕ) :
    (∑ j : Fin n, if hj : j.1 < k then f ⟨j.1, hj⟩ else 0) = ∑ j : Fin k, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < k),
    Finset.sum_eq_zero (s := Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k))
      fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2], add_zero]
  exact (Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨j.1, by omega⟩ : Fin n))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (@Fin.val n) h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by simp [j.2])).symm
private lemma bellStep_zero_of_ge {c : Fin (s + 1) → ℕ}
    (hsum_w : ∑ u : Fin (s + 1), (u.1 + 1) * c u = s + 1)
    {idx : Fin (s + 1)} (hk_pos : 0 < c idx) (j : Fin (s + 1)) (hj_ge : s - idx.1 ≤ j.1) :
    (if j = idx then c idx - 1 else c j) = 0 := by
  split_ifs with hj_idx
  · subst hj_idx; have hle := Finset.single_le_sum (f := fun u : Fin (s + 1) ↦ (u.1 + 1) * c u)
      (fun u _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hgt : s + 1 < (j.1 + 1) * 2 := by omega
    have hlt2 : c j < 2 := by nlinarith
    omega
  · by_contra hcj_ne
    have h2 := Finset.add_sum_erase Finset.univ (fun u : Fin (s + 1) ↦ (u.1 + 1) * c u)
      (Finset.mem_univ idx)
    have h3 := Finset.add_sum_erase (Finset.univ.erase idx) (fun u : Fin (s + 1) ↦ (u.1 + 1) * c u)
      (Finset.mem_erase.mpr ⟨hj_idx, Finset.mem_univ j⟩)
    have h1 : j.1 + 1 ≤ (j.1 + 1) * c j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hcj_ne)
    have h4 : idx.1 + 1 ≤ (idx.1 + 1) * c idx := Nat.le_mul_of_pos_right _ hk_pos; omega
private lemma prod_bellStep {c : Fin (s + 1) → ℕ}
    (hsum_w : ∑ u : Fin (s + 1), (u.1 + 1) * c u = s + 1)
    {idx : Fin (s + 1)} (hk_pos : 0 < c idx) (g : Fin (s + 1) → ℕ → ℝ)
    (hg0 : ∀ j : Fin (s + 1), s - idx.1 ≤ j.1 → g j 0 = 1) (factor : ℝ)
    (hg_step : g idx (c idx) = factor * g idx (c idx - 1)) : (∏ j : Fin (s + 1), g j (c j)) =
      factor * ∏ j : Fin (s - idx.1), g ⟨j.1, by omega⟩ (bellStep c idx j) := by
  let c' : Fin (s + 1) → ℕ := fun j ↦ if j = idx then c idx - 1 else c j
  have htrunc : (∏ j : Fin (s + 1), g j (c' j)) =
      ∏ j : Fin (s - idx.1), g ⟨j.1, by omega⟩ (c' ⟨j.1, by omega⟩) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : s - idx.1 ≤ s + 1)
    rw [← Fin.prod_congr' (fun j : Fin (s + 1) ↦ g j (c' j)) hd.symm, Fin.prod_univ_add,
      Finset.prod_eq_one fun (j : Fin d) _ ↦ by
        dsimp [c']; rw [bellStep_zero_of_ge hsum_w hk_pos _ (by simp), hg0 _ (by simp)], mul_one]
    rfl
  have hstep_eq : (fun j : Fin (s - idx.1) ↦ c' ⟨j.1, by omega⟩) = bellStep c idx :=
    funext fun j ↦ by simp [c', bellStep, Fin.ext_iff]
  rw [← hstep_eq, ← htrunc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), ← mul_assoc]
  exact congrArg₂ (· * ·) (by simp [c', hg_step])
    (Finset.prod_congr rfl fun j hj ↦ by simp [c', (Finset.mem_erase.mp hj).1])
private lemma mTerm_step (x : ℕ → ℝ) {c : Fin (s + 1) → ℕ} (hc : c ∈ bellCountSet (s + 1) (m + 1)) :
    mTerm (s + 1) x c = ∑ idx ∈ Finset.univ.filter (fun idx : Fin (s + 1) ↦ 0 < c idx),
        (Nat.choose s idx.1 : ℝ) * x (idx.1 + 1) * mTerm (s - idx.1) x (bellStep c idx) := by
  obtain ⟨hsum_w, _⟩ := mem_bellCountSet_iff.mp hc
  have hfac (a : ℕ) : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hsum_step : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (s + 1) ↦ 0 < c idx),
      ((s.factorial * ((idx.1 + 1) * c idx) : ℕ) : ℝ) = ((s + 1).factorial : ℝ) := by
    rw [Finset.sum_filter_of_ne fun idx _ hne ↦ by
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hne]
    norm_cast; rw [← Finset.mul_sum, hsum_w, mul_comm, ← Nat.factorial_succ]
  dsimp only [mTerm]; rw [div_mul_eq_mul_div, div_eq_iff (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    mul_ne_zero (hfac _) (pow_ne_zero _ (hfac _))), Finset.sum_mul]; symm
  simp_rw [← mul_assoc]; rw [← hsum_step, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx hk ↦ ?_
  have hk_pos : 0 < c idx := (Finset.mem_filter.mp hk).2
  have hpx := (prod_bellStep hsum_w hk_pos (fun j n ↦ (x (j.1 + 1)) ^ n) (fun _ _ ↦ pow_zero _)
    (x (idx.1 + 1)) (by conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ'])).symm
  let D : ℝ := ∏ j : Fin (s - idx.1),
    ((bellStep c idx j).factorial : ℝ) * (((j.1 + 1).factorial : ℝ) ^ bellStep c idx j)
  have hpd := prod_bellStep hsum_w hk_pos
    (fun j n ↦ (n.factorial : ℝ) * (((j.1 + 1).factorial : ℝ) ^ n))
    (fun _ _ ↦ by simp) ((c idx * (idx.1 + 1).factorial : ℕ) : ℝ) (by
      have hnat : (c idx).factorial * (idx.1 + 1).factorial ^ c idx =
          c idx * (idx.1 + 1).factorial *
            ((c idx - 1).factorial * (idx.1 + 1).factorial ^ (c idx - 1)) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hk_pos
        rw [hk, add_comm 1 k, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ']; ring
      exact_mod_cast hnat)
  have hch : (Nat.choose s idx.1 : ℝ) * (idx.1.factorial : ℝ) * ((s - idx.1).factorial : ℝ) =
      (s.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp idx.2)
  have hkp1 : ((idx.1 + 1).factorial : ℝ) = ((idx.1 : ℝ) + 1) * (idx.1.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  rw [hpd, mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero (hfac _) (pow_ne_zero _ (hfac _)))]
  calc (Nat.choose s idx.1 : ℝ) * x (idx.1 + 1) * ((s - idx.1).factorial : ℝ) *
        (∏ j : Fin (s - idx.1), (x (j.1 + 1)) ^ bellStep c idx j) *
        (((c idx * (idx.1 + 1).factorial : ℕ) : ℝ) * D)
      _ = ((Nat.choose s idx.1 : ℝ) * (idx.1.factorial : ℝ) * ((s - idx.1).factorial : ℝ)) *
            ((idx.1 : ℝ) + 1) * (c idx : ℝ) *
            (x (idx.1 + 1) * ∏ j : Fin (s - idx.1), (x (j.1 + 1)) ^ bellStep c idx j) * D := by
          push_cast; rw [hkp1]; ring
      _ = _ := by rw [hch, hpx]; push_cast; ring
private lemma bellStep_mem {c : Fin (s + 1) → ℕ}
    (hc : c ∈ bellCountSet (s + 1) (m + 1)) {idx : Fin (s + 1)} (hk_pos : 0 < c idx) :
    bellStep c idx ∈ bellCountSet (s - idx.1) m := by
  obtain ⟨hsum_w, hsum_m⟩ := mem_bellCountSet_iff.mp hc
  let c' : Fin (s + 1) → ℕ := fun j ↦ if j = idx then c idx - 1 else c j
  have hstep (w : Fin (s + 1) → ℕ) :
      (∑ j : Fin (s - idx.1), w ⟨j.1, by omega⟩ * bellStep c idx j) + w idx * c idx =
      (∑ j : Fin (s + 1), w j * c j) + w idx * (c idx - 1) := by
    have htr : (∑ j : Fin (s + 1), w j * c' j) =
        ∑ j : Fin (s - idx.1), w ⟨j.1, by omega⟩ * bellStep c idx j := by
      rw [← sum_fin_dite_lt (by omega : s - idx.1 ≤ s + 1)
          (fun j : Fin (s - idx.1) ↦ w ⟨j.1, by omega⟩ * bellStep c idx j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hj
      · simp [c', bellStep, Fin.ext_iff]
      · dsimp [c']; rw [bellStep_zero_of_ge hsum_w hk_pos j (Nat.not_lt.mp hj), mul_zero]
    rw [← htr, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ w j * c j) (Finset.mem_univ idx)]
    dsimp only [c']; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_congr rfl fun j hj ↦
      by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1]]; ring
  have hw := hstep (fun j ↦ j.1 + 1); have hm := hstep (fun _ ↦ 1); simp only [one_mul] at hw hm
  have hck : (idx.1 + 1) * c idx = (idx.1 + 1) * (c idx - 1) + (idx.1 + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos]; exact Nat.mul_succ (idx.1 + 1) (c idx - 1)
  rw [hsum_w, hck] at hw; rw [hsum_m] at hm; exact mem_bellCountSet_iff.mpr ⟨by omega, by omega⟩
private lemma bellExt_mem {idx : Fin (s + 1)} {c' : Fin (s - idx.1) → ℕ}
    (hc' : c' ∈ bellCountSet (s - idx.1) m) : bellExt idx c' ∈ bellCountSet (s + 1) (m + 1) := by
  obtain ⟨hsum_w', hsum_m'⟩ := mem_bellCountSet_iff.mp hc'
  have hext (w : Fin (s + 1) → ℕ) : (∑ j : Fin (s + 1), w j * bellExt idx c' j) =
      (∑ j : Fin (s - idx.1), w ⟨j.1, by omega⟩ * c' j) + w idx := by
    simp_rw [bellExt, mul_add, mul_dite, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte, mul_one]; congr 1
    exact (sum_fin_dite_lt (by omega : s - idx.1 ≤ s + 1)
      (fun j : Fin (s - idx.1) ↦ w ⟨j.1, by omega⟩ * c' j)).trans rfl
  have hw := hext (fun j ↦ j.1 + 1); have hm := hext (fun _ ↦ 1); simp only [one_mul] at hm
  rw [hsum_w'] at hw; rw [hsum_m'] at hm; exact mem_bellCountSet_iff.mpr ⟨by omega, by omega⟩
end
/-- Multinomial sum formula for partial exponential Bell polynomials:
$B_{s,m}(x) = \sum \frac{s!}{\prod_{j=1}^s c_j! (j!)^{c_j}} \prod_{j=1}^s x_j^{c_j}$ over
$c_1 + 2c_2 + \dots + s c_s = s$, $c_1 + \dots + c_s = m$. -/
theorem expBellPoly_eq_sum_counts (s m : ℕ) (x : ℕ → ℝ) :
    expBellPoly s m x = ∑ c ∈ bellCountSet s m, ((s.factorial : ℝ) /
          ∏ k : Fin s, ((c k).factorial : ℝ) * (((k.1 + 1).factorial : ℝ) ^ c k)) *
          ∏ k : Fin s, (x (k.1 + 1)) ^ c k := by
  change expBellPoly s m x = ∑ c ∈ bellCountSet s m, mTerm s x c
  induction s using Nat.strong_induction_on generalizing m with
  | ind s ih =>
    rcases s with _ | s
    · rcases m with _ | m
      · have huniv : bellCountSet 0 0 = {fun i ↦ Fin.elim0 i} := by
          ext c; rw [mem_bellCountSet_iff]; simp only [Finset.univ_eq_empty, Finset.sum_empty,
            and_self, true_iff, Finset.mem_singleton]; funext i; exact Fin.elim0 i
        rw [expBellPoly_zero_zero, huniv, Finset.sum_singleton]; simp [mTerm]
      · have hemp : bellCountSet 0 (m + 1) = ∅ := by ext c; rw [mem_bellCountSet_iff]; simp
        rw [expBellPoly_zero_succ, hemp, Finset.sum_empty]
    · rcases m with _ | m
      · have hemp : bellCountSet (s + 1) 0 = ∅ := by
          ext c; rw [mem_bellCountSet_iff]; simp only [Finset.notMem_empty, iff_false, not_and]
          intro _ h0; rw [Finset.sum_eq_zero_iff] at h0
          have : ∑ k : Fin (s + 1), (k.1 + 1) * c k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by rw [h0 k hk, mul_zero]
          omega
        rw [expBellPoly_succ_zero, hemp, Finset.sum_empty]
      · rw [expBellPoly_succ, Finset.sum_congr rfl fun k _ ↦ by rw [ih (s - k) (by omega) m],
          ← Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose s k : ℝ) * x (k + 1) *
            ∑ c ∈ bellCountSet (s - k) m, mTerm (s - k) x c) (s + 1),
          Finset.sum_congr rfl fun c hc ↦ mTerm_step x hc]
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_; simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine congrArg ((Nat.choose s idx.1 : ℝ) * x (idx.1 + 1) * ·) (Finset.sum_bij
            (fun c' _ ↦ bellExt idx c')
            (fun _ hc' ↦ Finset.mem_filter.mpr ⟨bellExt_mem hc', by simp [bellExt]⟩)
            (fun _ _ _ _ heq ↦ funext fun j ↦ by
              have h := congrFun heq ⟨j.1, by omega⟩
              simp only [bellExt, j.2, ↓reduceDIte, Fin.eta] at h; omega)
            (fun c hc ↦ by
              obtain ⟨hcB, hk_pos⟩ := Finset.mem_filter.mp hc
              refine ⟨bellStep c idx, bellStep_mem hcB hk_pos, funext fun j ↦ ?_⟩
              by_cases hj_lt : j.1 < s - idx.1
              · by_cases hji : j = idx
                · subst hji; simp [bellExt, bellStep, hj_lt]; omega
                · simp [bellExt, bellStep, hj_lt, hji, (Fin.val_ne_of_ne hji : j.1 ≠ idx.1)]
              · have h0 := bellStep_zero_of_ge
                  (mem_bellCountSet_iff.mp hcB).1 hk_pos j (Nat.not_lt.mp hj_lt)
                by_cases hji : j = idx
                · subst hji; simp only [bellExt, hj_lt, ↓reduceDIte, ↓reduceIte, zero_add] at h0 ⊢
                  omega
                · simp only [hji, ↓reduceIte] at h0
                  simp only [bellExt, hj_lt, ↓reduceDIte, hji, ↓reduceIte, add_zero, h0])
            (fun c' _ ↦ congrArg (mTerm (s - idx.1) x) (funext fun j ↦ by
              by_cases hji : j.1 = idx.1
              · have hidx : (⟨j.1, by omega⟩ : Fin (s + 1)) = idx := Fin.ext hji
                have hidx_lt : idx.1 < s - idx.1 := by (conv_lhs => rw [← hji]); exact j.2
                simp only [bellStep, ite_eq_left_iff.mpr fun h ↦ absurd hji h,
                  hidx, bellExt, hidx_lt, ↓reduceDIte,
                  show (⟨idx.1, hidx_lt⟩ : Fin (s - idx.1)) = j from Fin.ext hji.symm,
                  ↓reduceIte]; omega
              · have hidx : (⟨j.1, by omega⟩ : Fin (s + 1)) ≠ idx :=
                  fun h ↦ hji (congrArg (@Fin.val (s + 1)) h)
                simp [bellStep, bellExt, j.2, hji, hidx])))
end ExpBellPoly
/-! ### Indexed Bell Polynomials, Master Exponential Chain Rule, and Low-Order Examples -/
section ConformalBell
/-- Minimum element of a finite set of natural numbers (`0` when empty). -/
noncomputable def blockMin (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0
/-- Minimum elements of distinct blocks in a finite partition are distinct. -/
lemma blockMin_injOn {s : ℕ} (p : Finpartition (Finset.range s)) : Set.InjOn blockMin p.parts := by
  intro S₁ hS₁ S₂ hS₂ heq
  have h1 := p.nonempty_of_mem_parts hS₁; have h2 := p.nonempty_of_mem_parts hS₂
  simp only [blockMin, h1, h2, ↓reduceDIte] at heq
  exact p.eq_of_mem_parts hS₁ hS₂ (Finset.min'_mem S₁ h1) (heq ▸ Finset.min'_mem S₂ h2)
/-- Canonical `k`-th block of `p : Finpartition (Finset.range s)`, ordered by minimum element. -/
noncomputable def blockByMin {s : ℕ} (p : Finpartition (Finset.range s))
    (k : Fin p.parts.card) : Finset ℕ := p.part ((p.parts.image blockMin).orderIsoOfFin
    (Finset.card_image_of_injOn (blockMin_injOn p)) k).1
private noncomputable def minIso {s : ℕ} (p : Finpartition (Finset.range s)) :
    Fin p.parts.card ≃o ↥(p.parts.image blockMin) :=
  (p.parts.image blockMin).orderIsoOfFin (Finset.card_image_of_injOn (blockMin_injOn p))
private lemma blockMin_iso_mem {s : ℕ} (p : Finpartition (Finset.range s)) (k : Fin p.parts.card) :
    ∃ S ∈ p.parts, (minIso p k).1 ∈ S ∧ blockMin S = (minIso p k).1 := by
  obtain ⟨S, hS, hSeq⟩ := Finset.mem_image.mp (minIso p k).2
  have h1 := p.nonempty_of_mem_parts hS; refine ⟨S, hS, ?_, hSeq⟩
  rw [← hSeq]; simp only [blockMin, h1, ↓reduceDIte]; exact Finset.min'_mem S h1
theorem blockByMin_mem {s : ℕ} (p : Finpartition (Finset.range s)) (k : Fin p.parts.card) :
    blockByMin p k ∈ p.parts := by
  obtain ⟨S, hS, hmin, _⟩ := blockMin_iso_mem p k
  change p.part (minIso p k).1 ∈ p.parts; rwa [p.part_eq_of_mem hS hmin]
private lemma blockMin_blockByMin {s : ℕ} (p : Finpartition (Finset.range s))
    (k : Fin p.parts.card) : blockMin (blockByMin p k) = (minIso p k).1 := by
  obtain ⟨S, hS, hmin, hSeq⟩ := blockMin_iso_mem p k
  change blockMin (p.part (minIso p k).1) = _; rw [p.part_eq_of_mem hS hmin, hSeq]
theorem blockByMin_injective {s : ℕ} (p : Finpartition (Finset.range s)) :
    Function.Injective (blockByMin p) := fun k₁ k₂ h ↦ by
  have h' := congrArg blockMin h; rw [blockMin_blockByMin, blockMin_blockByMin] at h'
  exact (minIso p).injective (Subtype.ext h')
private lemma univ_image_blockByMin {s : ℕ} (p : Finpartition (Finset.range s)) :
    Finset.univ.image (blockByMin p) = p.parts := by
  refine Finset.eq_of_subset_of_card_le (fun _ hS ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hS; exact blockByMin_mem p k) ?_
  rw [Finset.card_image_of_injective _ (blockByMin_injective p), Finset.card_univ, Fintype.card_fin]
theorem prod_blockByMin {s : ℕ} (p : Finpartition (Finset.range s)) (f : Finset ℕ → ℝ) :
    (∏ S ∈ p.parts, f S) = ∏ k : Fin p.parts.card, f (blockByMin p k) := by
  conv_lhs => rw [← univ_image_blockByMin p]
  exact Finset.prod_image fun k₁ _ k₂ _ h ↦ blockByMin_injective p h
/-- Indexed partial exponential Bell polynomial $B^{\mathrm{idx}}_{s,m}(q, t, I)$. -/
noncomputable def indexedBellPoly {r : ℕ} (s m : ℕ) (q : ℝ → Fin r → ℝ) (t : ℝ)
    (I : Fin m → Fin r) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Finpartition (Finset.range s))).filter (fun p ↦ p.parts.card = m),
    if hp : p.parts.card = m then
      ∏ k : Fin m, iteratedDeriv ((blockByMin p (finCongr hp.symm k)).card) (fun τ ↦ q τ (I k)) t
    else 0
/-- Contracted higher-order conformal Bell operator $\mathcal{B}_s$. -/
noncomputable def conformalBell {r : ℕ} (s : ℕ) (σ : (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (s + 1), ∑ I : Fin m → Fin r, phiTensor σ (q t) I * indexedBellPoly s m q t I
theorem conformalBell_def {r : ℕ} (s : ℕ) (σ : (Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) :
    conformalBell s σ q t = ∑ m ∈ Finset.range (s + 1), ∑ I : Fin m → Fin r,
        phiTensor σ (q t) I * indexedBellPoly s m q t I := rfl
@[simp] theorem conformalBell_zero {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) :
    conformalBell 0 σ q t = 1 := by
  have huniv0 : (Finset.univ : Finset (Fin 0 → Fin r)) = {fun i ↦ Fin.elim0 i} := by
    ext I; simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]; ext i; exact Fin.elim0 i
  have huniv_p : (Finset.univ : Finset (Finpartition (Finset.range 0))) = {⊥} := by
    ext p; simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
    refine Finpartition.ext (Finset.eq_empty_of_forall_notMem fun S hS ↦ p.bot_notMem ?_)
    have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
      have := p.le hS hx; simp at this
    rwa [hS0] at hS
  rw [conformalBell, Finset.sum_range_one, huniv0, Finset.sum_singleton, phiTensor_zero, one_mul]
  unfold indexedBellPoly; rw [huniv_p, Finset.filter_singleton]; split_ifs with h
  · rw [Finset.sum_singleton]; rfl
  · exact absurd (rfl : (⊥ : Finpartition (Finset.range 0)).parts.card = 0) h
theorem conformalBell_eq_sum_Icc {r s : ℕ} (hs : 1 ≤ s) (σ : (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) :
    conformalBell s σ q t = ∑ m ∈ Finset.Icc 1 s, ∑ I : Fin m → Fin r,
        phiTensor σ (q t) I * indexedBellPoly s m q t I := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs
  have hIcc : Finset.Icc 1 (1 + s') = (Finset.range (1 + s')).image (· + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨a, _, h⟩ ↦ ⟨by omega, by omega⟩⟩
  have h0 : (∑ I : Fin 0 → Fin r, phiTensor σ (q t) I * indexedBellPoly (1 + s') 0 q t I) = 0 :=
    Finset.sum_eq_zero fun I _ ↦ by
      have hidx : indexedBellPoly (1 + s') 0 q t I = 0 := by
        unfold indexedBellPoly; refine Finset.sum_eq_zero fun p hp ↦ ?_
        exact absurd (Finset.card_eq_zero.mp (Finset.mem_filter.mp hp).2)
          (p.parts_nonempty (by simp [Finset.bot_eq_empty])).ne_empty
      rw [hidx, mul_zero]
  rw [conformalBell, Finset.sum_range_succ', h0, add_zero, hIcc,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
section
variable {r s : ℕ}
private lemma blockMin_lt_of_mem_range {S : Finset ℕ} (hS : S.Nonempty)
    (hsub : S ⊆ Finset.range s) : blockMin S < s := by
  simp only [blockMin, hS, ↓reduceDIte]; exact Finset.mem_range.mp (hsub (Finset.min'_mem S hS))
private lemma fp_parts_card_le (p : Finpartition (Finset.range s)) : p.parts.card ≤ s :=
  p.card_parts_le_card.trans (by rw [Finset.card_range])
private lemma blockByMin_eq_of_blockMin_eq (p : Finpartition (Finset.range s))
    (k : Fin p.parts.card) {S : Finset ℕ} (hS : S ∈ p.parts)
    (hmin : blockMin S = blockMin (blockByMin p k)) : blockByMin p k = S :=
  blockMin_injOn p (blockByMin_mem p k) hS hmin.symm
private lemma orderIsoOfFin_val_congr {s₁ s₂ : Finset ℕ} (hs : s₁ = s₂) {n₁ n₂ : ℕ}
    (hn : n₁ = n₂) (h₁ : s₁.card = n₁) (h₂ : s₂.card = n₂) (k : Fin n₁) :
    (s₁.orderIsoOfFin h₁ k).1 = (s₂.orderIsoOfFin h₂ (finCongr hn k)).1 := by subst hs hn; rfl
private noncomputable def insSingFP (p : Finpartition (Finset.range s)) :
    Finpartition (Finset.range (s + 1)) :=
  (fpInsertSingleton Finset.notMem_range_self p).copy Finset.range_add_one.symm
private lemma insSingFP_card (p : Finpartition (Finset.range s)) :
    (insSingFP p).parts.card = p.parts.card + 1 := Finset.card_insert_of_notMem fun hm ↦
    Finset.notMem_range_self (p.le hm (Finset.mem_singleton_self s))
private noncomputable def insBlkFP (p : Finpartition (Finset.range s))
    (T : Finset ℕ) (hT : T ∈ p.parts) : Finpartition (Finset.range (s + 1)) :=
  (fpInsertInBlock Finset.notMem_range_self p T hT).copy Finset.range_add_one.symm
private lemma insBlkFP_card (p : Finpartition (Finset.range s))
    (T : Finset ℕ) (hT : T ∈ p.parts) : (insBlkFP p T hT).parts.card = p.parts.card := by
  have hnot : insert s T ∉ p.parts.erase T := fun hm ↦
    Finset.notMem_range_self (p.le (Finset.mem_of_mem_erase hm) (Finset.mem_insert_self s T))
  rw [insBlkFP, Finpartition.copy_parts]; dsimp only [fpInsertInBlock]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hT,
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨T, hT⟩)]
private lemma blockByMin_insSingFP (p : Finpartition (Finset.range s))
    (k : Fin (p.parts.card + 1)) : blockByMin (insSingFP p) (finCongr (insSingFP_card p).symm k) =
      Fin.lastCases ({s} : Finset ℕ) (fun j ↦ blockByMin p j) k := by
  have himg_eq : (insSingFP p).parts.image blockMin = insert s (p.parts.image blockMin) := by
    rw [insSingFP, Finpartition.copy_parts]
    exact (Finset.image_insert _ _ _).trans (by simp [blockMin])
  have hs_not : s ∉ p.parts.image blockMin := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun S hS ↦ Nat.ne_of_lt (blockMin_lt_of_mem_range (p.nonempty_of_mem_parts hS) (p.le hS))
  have hcard : (insert s (p.parts.image blockMin)).card = p.parts.card + 1 := by
    rw [Finset.card_insert_of_notMem hs_not, Finset.card_image_of_injOn (blockMin_injOn p)]
  let f : Fin (p.parts.card + 1) → ℕ := Fin.snoc (fun i ↦ (minIso p i).1) s
  let g : Fin (p.parts.card + 1) ↪o ℕ := OrderEmbedding.ofStrictMono f fun a b hab ↦ by
    revert a b; refine Fin.lastCases (fun b hab ↦ False.elim (Fin.not_lt.mpr (Fin.le_last b) hab))
      (fun a' ↦ Fin.lastCases (fun _ ↦ ?_) (fun b' hab ↦ ?_))
    · simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
      obtain ⟨S, hS, hSeq⟩ := Finset.mem_image.mp (minIso p a').2
      rw [← hSeq]; exact blockMin_lt_of_mem_range (p.nonempty_of_mem_parts hS) (p.le hS)
    · simp only [f, Fin.snoc_castSucc] at hab ⊢; exact (minIso p).strictMono hab
  have hg_app : ∀ u, g u = f u := fun u ↦ congrFun (OrderEmbedding.coe_ofStrictMono _) u
  have hg : g = (insert s (p.parts.image blockMin)).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun u ↦ Fin.lastCases (by simp [f, hg_app])
      (fun u' ↦ Finset.mem_insert_of_mem (by simp [f, hg_app])) u
  have h1 (u : Fin (p.parts.card + 1)) :
      (minIso (insSingFP p) (finCongr (insSingFP_card p).symm u)).1 =
      (insert s (p.parts.image blockMin)).orderEmbOfFin hcard u :=
    orderIsoOfFin_val_congr himg_eq (insSingFP_card p) _ hcard _
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp only [Fin.lastCases_last]; refine blockByMin_eq_of_blockMin_eq _ _
      (by rw [insSingFP, Finpartition.copy_parts]; exact Finset.mem_insert_self _ _) ?_
    rw [blockMin_blockByMin, h1, ← hg, hg_app]; simp [f, blockMin]
  · simp only [Fin.lastCases_castSucc]; refine blockByMin_eq_of_blockMin_eq _ _
      (by rw [insSingFP, Finpartition.copy_parts]
          exact Finset.mem_insert_of_mem (blockByMin_mem p j)) ?_
    rw [blockMin_blockByMin, blockMin_blockByMin, h1, ← hg, hg_app]; simp [f]
private lemma blockMin_insert_of_lt {T : Finset ℕ} (hT : T.Nonempty) (hlt : blockMin T < s) :
    blockMin (insert s T) = blockMin T := by
  have hins : (insert s T).Nonempty := Finset.insert_nonempty s T
  simp only [blockMin, hT, hins, ↓reduceDIte] at hlt ⊢; refine le_antisymm
    (Finset.min'_le (insert s T) (T.min' hT) (Finset.mem_insert_of_mem (Finset.min'_mem T hT)))
    (Finset.le_min' (insert s T) hins (T.min' hT) fun x hx ↦ ?_)
  rcases Finset.mem_insert.mp hx with rfl | hxT; exacts [le_of_lt hlt, Finset.min'_le T x hxT]
private lemma blockByMin_insBlkFP (p : Finpartition (Finset.range s)) (j₀ j : Fin p.parts.card) :
    blockByMin (insBlkFP p (blockByMin p j₀) (blockByMin_mem p j₀))
        (finCongr (insBlkFP_card p _ (blockByMin_mem p j₀)).symm j) =
      if j = j₀ then insert s (blockByMin p j₀) else blockByMin p j := by
  let T := blockByMin p j₀; have hT : T ∈ p.parts := blockByMin_mem p j₀
  let p' := insBlkFP p T hT; have hcard := insBlkFP_card p T hT
  have hTne : T.Nonempty := p.nonempty_of_mem_parts hT
  have hTmin := blockMin_insert_of_lt hTne (blockMin_lt_of_mem_range hTne (p.le hT))
  have himg_eq : p'.parts.image blockMin = p.parts.image blockMin := by
    dsimp only [p', insBlkFP]; rw [Finpartition.copy_parts]; dsimp only [fpInsertInBlock]
    rw [Finset.image_insert, hTmin]; ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]; exact ⟨fun hx ↦ by
      rcases hx with rfl | ⟨S, ⟨_, hS⟩, rfl⟩; exacts [⟨T, hT, rfl⟩, ⟨S, hS, rfl⟩],
      fun ⟨S, hS, hx⟩ ↦ if hST : S = T then Or.inl (hST ▸ hx.symm) else Or.inr ⟨S, ⟨hST, hS⟩, hx⟩⟩
  have hmin_eq : blockMin (blockByMin p' (finCongr hcard.symm j)) = blockMin (blockByMin p j) := by
    rw [blockMin_blockByMin, blockMin_blockByMin]
    exact (orderIsoOfFin_val_congr himg_eq hcard _ _ _).trans rfl
  split_ifs with hj
  · subst hj; refine blockByMin_eq_of_blockMin_eq p' _ ?_ (hTmin.trans hmin_eq.symm)
    dsimp only [p', insBlkFP]; rw [Finpartition.copy_parts]; exact Finset.mem_insert_self _ _
  · refine blockByMin_eq_of_blockMin_eq p' _ ?_ hmin_eq.symm
    dsimp only [p', insBlkFP]; rw [Finpartition.copy_parts]; exact Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun h ↦ hj (blockByMin_injective p h), blockByMin_mem p j⟩)
private lemma conformalBell_eq_sum_finpartition (s : ℕ) (σ : (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) : conformalBell s σ q t =
      ∑ p : Finpartition (Finset.range s), ∑ I : Fin p.parts.card → Fin r, phiTensor σ (q t) I *
        ∏ k : Fin p.parts.card, iteratedDeriv ((blockByMin p k).card) (fun τ ↦ q τ (I k)) t := by
  rw [conformalBell]; simp_rw [indexedBellPoly, Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
  refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_).trans
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (s + 1))
      (g := fun p : Finpartition (Finset.range s) ↦ p.parts.card)
      (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (fp_parts_card_le p))) _)
  have hpm : p.parts.card = m := (Finset.mem_filter.mp hp).2; subst hpm; simp
private lemma differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} {x : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by classical
  exact (hasFDerivAt_finset_prod fun i hi ↦ (hf i hi).hasFDerivAt).differentiableAt
private lemma hasDerivAt_finset_sum {ι : Type*} (u : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (t : ℝ) (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun τ ↦ ∑ i ∈ u, f i τ) (∑ i ∈ u, f' i) t := by
  convert HasDerivAt.sum (u := u) hf using 1; ext τ; exact (Finset.sum_apply τ u f).symm
private lemma deriv_comp_coord {f : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (q t)) (hq : DifferentiableAt ℝ q t) : deriv (fun τ ↦ f (q τ)) t =
      ∑ i : Fin r, fderiv ℝ f (q t) (coordVec i) * deriv (fun τ ↦ q τ i) t := by
  have hdecomp : deriv q t = ∑ i : Fin r, deriv (fun τ ↦ q τ i) t • coordVec i := by
    ext j; rw [← (hasDerivAt_pi.mp hq.hasDerivAt j).deriv, Finset.sum_apply]
    simp [coordVec, Pi.single_apply]
  change deriv (f ∘ q) t = _
  rw [(hf.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt).deriv, hdecomp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
private lemma differentiableAt_phiTensor {m : ℕ} {σ : (Fin r → ℝ) → ℝ} {x : Fin r → ℝ}
    (hσ : ContDiffAt ℝ (m + 1) σ x) (I : Fin m → Fin r) :
    DifferentiableAt ℝ (fun y ↦ phiTensor σ y I) x := by
  simp_rw [phiTensor_def]; exact DifferentiableAt.fun_sum fun p _ ↦
    (differentiableAt_finset_prod fun S _ ↦ differentiableAt_partialCoord (hσ.of_le
      (by exact_mod_cast Nat.add_le_add_right (by simpa using S.card_le_univ) 1)) _).const_mul _
private lemma differentiableAt_iteratedDeriv_comp (k : ℕ) {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ (k + 1) q t) (i : Fin r) :
    DifferentiableAt ℝ (fun τ ↦ iteratedDeriv k (fun u ↦ q u i) τ) t := by
  have h1 : ContDiffAt ℝ (1 + ↑k) (fun u ↦ q u i) t := by
    rw [add_comm]; exact (contDiffAt_pi.mp hq) i
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
    (fun _ ↦ (1 : ℝ))).differentiableAt).comp t
    ((h1.iteratedFDeriv_right (m := 1) le_rfl).differentiableAt (by simp))
private lemma differentiableAt_blockProd {s : ℕ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ (s + 1) q t) (p : Finpartition (Finset.range s))
    (I : Fin p.parts.card → Fin r) :
    DifferentiableAt ℝ (fun τ ↦ ∏ k : Fin p.parts.card,
      iteratedDeriv ((blockByMin p k).card) (fun u ↦ q u (I k)) τ) t :=
  differentiableAt_finset_prod fun k _ ↦ differentiableAt_iteratedDeriv_comp _
    (hq.of_le (by exact_mod_cast Nat.succ_le_succ ((Finset.card_le_card (p.le
      (blockByMin_mem p k))).trans (by rw [Finset.card_range])))) (I k)
private lemma phiTensor_comp_finCongr {a b : ℕ} (h : a = b) (σ : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ)
    (I : Fin b → Fin r) : phiTensor σ x (I ∘ finCongr h) = phiTensor σ x I := by subst h; rfl
private lemma sum_comp_finCongr {a b : ℕ} (h : a = b) (F : (Fin a → Fin r) → ℝ)
    (G : (Fin b → Fin r) → ℝ) (hFG : ∀ I : Fin b → Fin r, F (I ∘ finCongr h) = G I) :
    (∑ I' : Fin a → Fin r, F I') = ∑ I : Fin b → Fin r, G I := by
  subst h; exact Finset.sum_congr rfl fun I _ ↦ hFG I
private lemma contDiffAt_comp_nhds_of_le {m n : ℕ} (hmn : m ≤ n) {σ : (Fin r → ℝ) → ℝ}
    {q : ℝ → Fin r → ℝ} {t : ℝ} (hσ : ContDiffAt ℝ n σ (q t)) (hq : ContDiffAt ℝ n q t) :
    ∀ᶠ τ in nhds t, ContDiffAt ℝ m σ (q τ) ∧ ContDiffAt ℝ m q τ :=
  ((hq.continuousAt.eventually ((hσ.eventually (by simp)).mono fun _ hy ↦
    hy.of_le (by exact_mod_cast hmn))).and
    ((hq.eventually (by simp)).mono fun _ hτ ↦ hτ.of_le (by exact_mod_cast hmn)))
end
/-- Inductive recurrence for $\mathcal{B}_{s+1}$. -/
theorem conformalBell_succ {r s : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hσ : ContDiffAt ℝ (s + 1) σ (q t)) (hq : ContDiffAt ℝ (s + 1) q t) :
    conformalBell (s + 1) σ q t = deriv (fun τ ↦ conformalBell s σ q τ) t -
        (∑ i : Fin r, partialCoord σ (q t) ![i] * deriv (fun τ ↦ q τ i) t) *
          conformalBell s σ q t := by
  have hs : s ∉ Finset.range s := Finset.notMem_range_self
  have hq_diff := hq.differentiableAt (by simp)
  let d (p : Finpartition (Finset.range s)) (k : Fin p.parts.card) (i : Fin r) (τ : ℝ) : ℝ :=
    iteratedDeriv ((blockByMin p k).card) (fun u ↦ q u i) τ
  let term (p : Finpartition (Finset.range (s + 1))) : ℝ :=
    ∑ I : Fin p.parts.card → Fin r, phiTensor σ (q t) I *
      ∏ k : Fin p.parts.card, iteratedDeriv ((blockByMin p k).card) (fun τ ↦ q τ (I k)) t
  rw [conformalBell_eq_sum_finpartition, sum_finpartition_copy Finset.range_add_one,
    sum_finpartition_insert hs]
  change (∑ p : Finpartition (Finset.range s), term (insSingFP p)) +
    (∑ p : Finpartition (Finset.range s), ∑ T ∈ p.parts.attach, term (insBlkFP p T.1 T.2)) = _
  have hsing : (∑ p : Finpartition (Finset.range s), term (insSingFP p)) =
      (∑ p : Finpartition (Finset.range s), ∑ I : Fin p.parts.card → Fin r,
        deriv (fun τ ↦ phiTensor σ (q τ) I) t * ∏ k : Fin p.parts.card, d p k (I k) t) -
      (∑ i : Fin r, partialCoord σ (q t) ![i] * deriv (fun τ ↦ q τ i) t) *
        conformalBell s σ q t := by
    rw [conformalBell_eq_sum_finpartition, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsnoc_bij : term (insSingFP p) = ∑ I : Fin p.parts.card → Fin r, ∑ i : Fin r,
        phiTensor σ (q t) (Fin.snoc I i) *
          ((∏ j : Fin p.parts.card, d p j (I j) t) * deriv (fun τ ↦ q τ i) t) := by
      refine (sum_comp_finCongr (insSingFP_card p) _ (fun J : Fin (p.parts.card + 1) → Fin r ↦
          phiTensor σ (q t) J * ((∏ j : Fin p.parts.card, d p j (J j.castSucc) t) *
            deriv (fun τ ↦ q τ (J (Fin.last p.parts.card))) t)) fun J ↦ ?_).trans ?_
      · rw [phiTensor_comp_finCongr, ← Equiv.prod_comp (finCongr (insSingFP_card p).symm),
          Fin.prod_univ_castSucc, blockByMin_insSingFP p (Fin.last p.parts.card)]
        simp only [Fin.lastCases_last, Finset.card_singleton, iteratedDeriv_one]; congr 2
        exact Finset.prod_congr rfl fun j _ ↦ by rw [blockByMin_insSingFP p j.castSucc]; simp [d]
      · rw [← Fintype.sum_prod_type']; exact (Finset.sum_bij
          (fun (x : (Fin p.parts.card → Fin r) × Fin r) _ ↦ Fin.snoc x.1 x.2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Prod.ext (funext fun j ↦ by simpa using congrFun heq j.castSucc)
            (by simpa using congrFun heq (Fin.last p.parts.card)))
          (fun J _ ↦ ⟨(Fin.init J, J (Fin.last p.parts.card)), Finset.mem_univ _,
            Fin.snoc_init_self J⟩) (fun _ _ ↦ by simp)).symm
    rw [hsnoc_bij, Finset.sum_mul]; simp_rw [Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hσ_p : ContDiffAt ℝ (p.parts.card + 1) σ (q t) :=
      hσ.of_le (by exact_mod_cast Nat.succ_le_succ (fp_parts_card_le p))
    rw [deriv_comp_coord (differentiableAt_phiTensor hσ_p I) hq_diff, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [phiTensor_snoc hσ_p I i]; ring
  have hblock :
      (∑ p : Finpartition (Finset.range s), ∑ T ∈ p.parts.attach, term (insBlkFP p T.1 T.2)) =
      ∑ p : Finpartition (Finset.range s), ∑ I : Fin p.parts.card → Fin r, phiTensor σ (q t) I *
        deriv (fun τ ↦ ∏ j : Fin p.parts.card, d p j (I j) τ) t := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_; have hprod_eq (j₀ : Fin p.parts.card) :
        term (insBlkFP p (blockByMin p j₀) (blockByMin_mem p j₀)) =
          ∑ I : Fin p.parts.card → Fin r, phiTensor σ (q t) I *
            ((∏ j ∈ Finset.univ.erase j₀, d p j (I j) t) * deriv (d p j₀ (I j₀)) t) := by
      let p' := insBlkFP p (blockByMin p j₀) (blockByMin_mem p j₀)
      have hc' := insBlkFP_card p (blockByMin p j₀) (blockByMin_mem p j₀)
      refine sum_comp_finCongr hc' _ _ fun I ↦ ?_; rw [phiTensor_comp_finCongr]; congr 1
      have hprod : (∏ k : Fin p'.parts.card,
          iteratedDeriv ((blockByMin p' k).card) (fun τ ↦ q τ ((I ∘ finCongr hc') k)) t) =
          ∏ j : Fin p.parts.card,
            iteratedDeriv ((if j = j₀ then insert s (blockByMin p j₀) else blockByMin p j).card)
              (fun τ ↦ q τ (I j)) t := by
        rw [← Equiv.prod_comp (finCongr hc'.symm)]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [blockByMin_insBlkFP p j₀ j, Function.comp_apply]
        exact congrArg (fun u ↦ iteratedDeriv _ (fun τ ↦ q τ (I u)) t) (by simp)
      have hs_not : s ∉ blockByMin p j₀ := fun hm ↦ hs (p.le (blockByMin_mem p j₀) hm)
      rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), mul_comm]; congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.card_insert_of_notMem hs_not,
          iteratedDeriv_succ]
    rw [(Finset.sum_bij (fun (j₀ : Fin p.parts.card) _ ↦
        (⟨blockByMin p j₀, blockByMin_mem p j₀⟩ : {T // T ∈ p.parts}))
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ blockByMin_injective p (congrArg Subtype.val h)) (fun T _ ↦ by
          obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (by rw [univ_image_blockByMin]; exact T.2)
          exact ⟨j₀, Finset.mem_univ _, Subtype.ext hj₀⟩) (fun _ _ ↦ rfl)).symm]
    simp_rw [hprod_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    have hfd := hasFDerivAt_finset_prod (s := Finset.univ) (f := fun j τ ↦ d p j (I j) τ) (x := t)
      fun j _ ↦ (differentiableAt_iteratedDeriv_comp ((blockByMin p j).card) (hq.of_le (by
        exact_mod_cast Nat.succ_le_succ ((Finset.card_le_card (p.le
          (blockByMin_mem p j))).trans (by rw [Finset.card_range])))) (I j)).hasDerivAt.hasFDerivAt
    rw [hfd.hasDerivAt.deriv]; dsimp only [d]; simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hder := hasDerivAt_finset_sum Finset.univ _ _ t fun p _ ↦
    hasDerivAt_finset_sum Finset.univ _ _ t fun I _ ↦ ((differentiableAt_phiTensor (hσ.of_le (by
          exact_mod_cast Nat.succ_le_succ (fp_parts_card_le p))) I).comp t hq_diff).hasDerivAt.mul
        (differentiableAt_blockProd hq p I).hasDerivAt
  rw [hsing, hblock]; simp_rw [conformalBell_eq_sum_finpartition]; erw [hder.deriv]
  simp_rw [Finset.sum_add_distrib]; dsimp only [Function.comp_def]; ring
/-- Higher-order exponential derivative identity:
$\frac{d^s}{dt^s}(e^{-\sigma(q(t))}) = e^{-\sigma(q(t))} \mathcal{B}_s(\sigma, q, t)$. -/
theorem iteratedDeriv_exp_neg_comp {r : ℕ} (s : ℕ) {σ : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    {t : ℝ} (hσ : ContDiffAt ℝ s σ (q t)) (hq : ContDiffAt ℝ s q t) :
    iteratedDeriv s (fun τ ↦ Real.exp (-σ (q τ))) t =
      Real.exp (-σ (q t)) * conformalBell s σ q t := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    have hev : (fun τ ↦ iteratedDeriv s (fun u ↦ Real.exp (-σ (q u))) τ) =ᶠ[nhds t]
        fun τ ↦ Real.exp (-σ (q τ)) * conformalBell s σ q τ :=
      (contDiffAt_comp_nhds_of_le (Nat.le_succ s) hσ hq).mono fun _ ⟨hστ, hqτ⟩ ↦ ih hστ hqτ
    have hq_diff := hq.differentiableAt (by simp); have hσ_diff := hσ.differentiableAt (by simp)
    have hbell_diff : DifferentiableAt ℝ (fun τ ↦ conformalBell s σ q τ) t := by
      simp_rw [conformalBell_eq_sum_finpartition]
      exact DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun I _ ↦
        ((differentiableAt_phiTensor (hσ.of_le (by
            exact_mod_cast Nat.succ_le_succ (fp_parts_card_le p))) I).comp t hq_diff).mul
          (differentiableAt_blockProd hq p I)
    have hexp_diff : DifferentiableAt ℝ (fun τ ↦ Real.exp (-σ (q τ))) t :=
      ((hσ_diff.comp t hq_diff).neg).exp
    have hcomp : deriv (fun τ ↦ Real.exp (-σ (q τ))) t =
        Real.exp (-σ (q t)) * deriv (fun τ ↦ -σ (q τ)) t :=
      ((hσ_diff.comp t hq_diff).neg.hasDerivAt.exp).deriv
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_fun_mul hexp_diff hbell_diff, hcomp, deriv.fun_neg,
      deriv_comp_coord hσ_diff hq_diff, conformalBell_succ hσ hq]; simp_rw [partialCoord_one]; ring
private lemma hasDerivAt_partialCoord {r m : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hσ : ContDiffAt ℝ (m + 1) σ (q t)) (hq : DifferentiableAt ℝ q t) (I : Fin m → Fin r) :
    HasDerivAt (fun τ ↦ partialCoord σ (q τ) I)
      (∑ k : Fin r, partialCoord σ (q t) (Fin.snoc I k) * deriv (fun u ↦ q u k) t) t := by
  have hd := ((differentiableAt_partialCoord hσ I).comp t hq).hasDerivAt
  change HasDerivAt (fun τ ↦ partialCoord σ (q τ) I)
    (deriv (fun τ ↦ partialCoord σ (q τ) I) t) t at hd
  rw [deriv_comp_coord (differentiableAt_partialCoord hσ I) hq] at hd
  simpa only [fderiv_partialCoord hσ I] using hd
private lemma hasDerivAt_iteratedDeriv_coord {r : ℕ} (k : ℕ) {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ (k + 1) q t) (i : Fin r) :
    HasDerivAt (fun τ ↦ iteratedDeriv k (fun u ↦ q u i) τ)
      (iteratedDeriv (k + 1) (fun u ↦ q u i) t) t := by
  have hd := (differentiableAt_iteratedDeriv_comp k hq i).hasDerivAt
  rwa [← congrFun iteratedDeriv_succ t] at hd
/-- Example 7.4: $\mathcal{B}_1 = -\sum_i \varphi_i \dot{q}^i$. -/
theorem conformalBell_one {r : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hσ : ContDiffAt ℝ 1 σ (q t)) (hq : ContDiffAt ℝ 1 q t) : conformalBell 1 σ q t =
      -(∑ i : Fin r, partialCoord σ (q t) ![i] * deriv (fun τ ↦ q τ i) t) := by
  rw [conformalBell_succ hσ hq]; simp only [conformalBell_zero, deriv_const', zero_sub, mul_one]
/-- Example 7.5: expansion of $\mathcal{B}_2$ in terms of $\Phi_1, \Phi_2$. -/
theorem conformalBell_two {r : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (q t)) (hq : ContDiffAt ℝ 2 q t) : conformalBell 2 σ q t =
      -(∑ i : Fin r, partialCoord σ (q t) ![i] * iteratedDeriv 2 (fun u ↦ q u i) t) +
        ∑ i : Fin r, ∑ j : Fin r,
          (partialCoord σ (q t) ![i] * partialCoord σ (q t) ![j] - partialCoord σ (q t) ![i, j]) *
            (deriv (fun u ↦ q u i) t * deriv (fun u ↦ q u j) t) := by
  let φ1 (i : Fin r) (τ : ℝ) := partialCoord σ (q τ) ![i]
  let φ2 (i j : Fin r) (τ : ℝ) := partialCoord σ (q τ) ![i, j]
  let dq1 (i : Fin r) (τ : ℝ) := deriv (fun u ↦ q u i) τ
  let dq2 (i : Fin r) (τ : ℝ) := iteratedDeriv 2 (fun u ↦ q u i) τ
  have hev : (fun τ ↦ conformalBell 1 σ q τ) =ᶠ[nhds t] fun τ ↦ -(∑ i, φ1 i τ * dq1 i τ) :=
    (contDiffAt_comp_nhds_of_le (by norm_num) hσ hq).mono fun _ ⟨hστ, hqτ⟩ ↦
      conformalBell_one hστ hqτ
  have hdq1 : ∀ i, HasDerivAt (dq1 i) (dq2 i t) t := fun i ↦ by
    simpa only [dq1, iteratedDeriv_one] using hasDerivAt_iteratedDeriv_coord 1 hq i
  have hder := (hasDerivAt_finset_sum Finset.univ _ _ t fun i _ ↦
    (hasDerivAt_partialCoord hσ (hq.differentiableAt (by simp)) ![i]).mul (hdq1 i)).neg
  rw [conformalBell_succ hσ hq, hev.deriv_eq,
    conformalBell_one (hσ.of_le (by norm_num)) (hq.of_le (by norm_num))]; erw [hder.deriv]
  simp_rw [show ∀ (i k : Fin r), Fin.snoc ![i] k = ![i, k] from
    fun i k ↦ by ext m; fin_cases m <;> rfl]
  change -(∑ i, ((∑ j, φ2 i j t * dq1 j t) * dq1 i t + φ1 i t * dq2 i t)) -
      (∑ i, φ1 i t * dq1 i t) * -(∑ j, φ1 j t * dq1 j t) =
    -(∑ i, φ1 i t * dq2 i t) + ∑ i, ∑ j, (φ1 i t * φ1 j t - φ2 i j t) * (dq1 i t * dq1 j t)
  simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, neg_add,
    ← Finset.sum_neg_distrib, sub_eq_add_neg]; conv_lhs => arg 1; arg 1; rw [Finset.sum_comm]
  rw [add_assoc, add_left_comm (∑ j, ∑ i, -(φ2 i j t * dq1 j t * dq1 i t))
    (∑ i, -(φ1 i t * dq2 i t))]; congr 1; simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    dsimp only [φ2]; rw [partialCoord_two_comm hσ j i]; ring
private lemma bell3_alg {r : ℕ} (a₁ : Fin r → ℝ) (a₂ : Fin r → Fin r → ℝ)
    (a₃ : Fin r → Fin r → Fin r → ℝ) (d₁ d₂ d₃ : Fin r → ℝ) (ha₂ : ∀ i j, a₂ i j = a₂ j i) :
    -(∑ i, ((∑ k, a₂ i k * d₁ k) * d₂ i + a₁ i * d₃ i)) +
      ∑ i, ∑ j, (((∑ k, a₂ i k * d₁ k) * a₁ j + a₁ i * (∑ k, a₂ j k * d₁ k) -
          ∑ k, a₃ i j k * d₁ k) * (d₁ i * d₁ j) +
        (a₁ i * a₁ j - a₂ i j) * (d₂ i * d₁ j + d₁ i * d₂ j)) -
      (∑ k, a₁ k * d₁ k) * (-(∑ i, a₁ i * d₂ i) +
        ∑ i, ∑ j, (a₁ i * a₁ j - a₂ i j) * (d₁ i * d₁ j)) =
    -(∑ i, a₁ i * d₃ i) + 3 * ∑ i, ∑ j, (a₁ i * a₁ j - a₂ i j) * (d₂ i * d₁ j) +
      ∑ i, ∑ j, ∑ k, (-a₁ i * a₁ j * a₁ k + a₁ i * a₂ j k +
        a₁ j * a₂ k i + a₁ k * a₂ i j - a₃ i j k) * (d₁ i * d₁ j * d₁ k) := by
  have hs1 : (∑ i, ∑ j, (a₁ i * a₁ j - a₂ i j) * (d₁ i * d₂ j)) =
      ∑ i, ∑ j, (a₁ j * a₁ i - a₂ j i) * (d₂ i * d₁ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hs2 : (∑ k, a₁ k * d₁ k) * (∑ i, a₁ i * d₂ i) = ∑ i, ∑ j, a₁ i * a₁ j * (d₂ i * d₁ j) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hs3 : (∑ k, a₁ k * d₁ k) * ∑ i, ∑ j, (a₁ i * a₁ j - a₂ i j) * (d₁ i * d₁ j) =
      ∑ i, ∑ j, ∑ k, a₁ k * (a₁ i * a₁ j - a₂ i j) * (d₁ i * d₁ j * d₁ k) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [mul_add, mul_neg, Finset.sum_add_distrib]; rw [hs1, hs2, hs3]
  simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_add, neg_neg,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : ∑ j, (-(a₂ i j * d₁ j * d₂ i) + (a₁ i * a₁ j * (d₂ i * d₁ j) + -a₂ i j * (d₂ i * d₁ j) +
      (a₁ j * a₁ i * (d₂ i * d₁ j) + -a₂ j i * (d₂ i * d₁ j))) + a₁ i * a₁ j * (d₂ i * d₁ j)) =
      ∑ j, (3 * (a₁ i * a₁ j * (d₂ i * d₁ j)) + 3 * (-a₂ i j * (d₂ i * d₁ j))) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ha₂ j i]; ring
  have ht : ∑ j, ∑ k, (a₂ i k * d₁ k * a₁ j * (d₁ i * d₁ j) + a₁ i * (a₂ j k * d₁ k) * (d₁ i * d₁ j)
      + -(a₃ i j k * d₁ k) * (d₁ i * d₁ j) + (-(a₁ k * (a₁ i * a₁ j) * (d₁ i * d₁ j * d₁ k)) +
      -(-(a₁ k * a₂ i j) * (d₁ i * d₁ j * d₁ k)))) = ∑ j, ∑ k, (-a₁ i * a₁ j * a₁ k *
      (d₁ i * d₁ j * d₁ k) + a₁ i * a₂ j k * (d₁ i * d₁ j * d₁ k) + a₁ j * a₂ k i *
      (d₁ i * d₁ j * d₁ k) + a₁ k * a₂ i j * (d₁ i * d₁ j * d₁ k) + -a₃ i j k *
      (d₁ i * d₁ j * d₁ k)) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [ha₂ k i]; ring
  simp only [Finset.sum_add_distrib] at hd ht ⊢; linarith
/-- Example 7.6: expansion of $\mathcal{B}_3$. -/
theorem conformalBell_three {r : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hσ : ContDiffAt ℝ 3 σ (q t)) (hq : ContDiffAt ℝ 3 q t) : conformalBell 3 σ q t =
      -(∑ i : Fin r, partialCoord σ (q t) ![i] * iteratedDeriv 3 (fun τ ↦ q τ i) t) +
        3 * ∑ i : Fin r, ∑ j : Fin r,
          (partialCoord σ (q t) ![i] * partialCoord σ (q t) ![j] - partialCoord σ (q t) ![i, j]) *
            (iteratedDeriv 2 (fun τ ↦ q τ i) t * deriv (fun τ ↦ q τ j) t) +
        ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
          (-partialCoord σ (q t) ![i] * partialCoord σ (q t) ![j] * partialCoord σ (q t) ![k] +
            partialCoord σ (q t) ![i] * partialCoord σ (q t) ![j, k] +
            partialCoord σ (q t) ![j] * partialCoord σ (q t) ![k, i] +
            partialCoord σ (q t) ![k] * partialCoord σ (q t) ![i, j] -
            partialCoord σ (q t) ![i, j, k]) *
            (deriv (fun τ ↦ q τ i) t * deriv (fun τ ↦ q τ j) t * deriv (fun τ ↦ q τ k) t) := by
  let φ1 (i : Fin r) (τ : ℝ) := partialCoord σ (q τ) ![i]
  let φ2 (i j : Fin r) (τ : ℝ) := partialCoord σ (q τ) ![i, j]
  let dq1 (i : Fin r) (τ : ℝ) := deriv (fun u ↦ q u i) τ
  let dq2 (i : Fin r) (τ : ℝ) := iteratedDeriv 2 (fun u ↦ q u i) τ
  have hσ2 : ContDiffAt ℝ 2 σ (q t) := hσ.of_le (by norm_num)
  have hq2 : ContDiffAt ℝ 2 q t := hq.of_le (by norm_num)
  have hev : (fun τ ↦ conformalBell 2 σ q τ) =ᶠ[nhds t] fun τ ↦
      -(∑ i, φ1 i τ * dq2 i τ) + ∑ i, ∑ j, (φ1 i τ * φ1 j τ - φ2 i j τ) * (dq1 i τ * dq1 j τ) :=
    (contDiffAt_comp_nhds_of_le (by norm_num) hσ hq).mono fun _ ⟨hστ, hqτ⟩ ↦
      conformalBell_two hστ hqτ; have hq_diff := hq.differentiableAt (by simp)
  have hp1 := fun (i : Fin r) ↦ hasDerivAt_partialCoord hσ2 hq_diff ![i]
  have hd1 : ∀ i, HasDerivAt (dq1 i) (dq2 i t) t := fun i ↦ by
    simpa only [dq1, iteratedDeriv_one] using hasDerivAt_iteratedDeriv_coord 1 hq2 i
  have hder := ((hasDerivAt_finset_sum Finset.univ _ _ t fun i _ ↦
      (hp1 i).mul (hasDerivAt_iteratedDeriv_coord 2 hq i)).neg).add
    (hasDerivAt_finset_sum Finset.univ _ _ t fun i _ ↦
      hasDerivAt_finset_sum Finset.univ _ _ t fun j _ ↦
        (((hp1 i).mul (hp1 j)).sub (hasDerivAt_partialCoord hσ hq_diff ![i, j])).mul
          ((hd1 i).mul (hd1 j)))
  rw [conformalBell_succ hσ hq, hev.deriv_eq, conformalBell_two hσ2 hq2]; erw [hder.deriv]
  simp_rw [show ∀ (i k : Fin r), Fin.snoc ![i] k = ![i, k] from
      fun i k ↦ by ext m; fin_cases m <;> rfl,
    show ∀ (i j k : Fin r), Fin.snoc ![i, j] k = ![i, j, k] from
      fun i j k ↦ by ext m; fin_cases m <;> rfl]
  exact bell3_alg (fun i ↦ φ1 i t) (fun i j ↦ φ2 i j t)
    (fun i j k ↦ partialCoord σ (q t) ![i, j, k]) (fun i ↦ dq1 i t) (fun i ↦ dq2 i t)
    (fun i ↦ iteratedDeriv 3 (fun u ↦ q u i) t) (partialCoord_two_comm hσ2)
end ConformalBell
end Papers.arxiv_2411_17300
