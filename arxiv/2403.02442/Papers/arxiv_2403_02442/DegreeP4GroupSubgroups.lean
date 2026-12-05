module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Papers.arxiv_2403_02442.DegreeP4Presentation

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Papers.arxiv_2403_02442.ArtinSchreierScaffold
import Papers.arxiv_2403_02442.DegreeP3Extensions
import Papers.arxiv_2403_02442.GroupPresentations

/-!
# Subgroup Structure of `DegreeP4Group` and Galois Transport

This module establishes the subgroup order, normality, and cardinality results for the canonical
central-series subgroups $\langle \sigma_4 \rangle$, $\langle \sigma_3, \sigma_4 \rangle$, and
$\langle \sigma_2, \sigma_3, \sigma_4 \rangle$ of `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` when
$a_1 b_3 = 0$ and $p \neq 2$, together with helper lemmas transporting those subgroups and
automorphism actions along a Galois group isomorphism
$\varphi : \mathrm{Gal}(K_4 / K_0) \simeq_* G_{\vec{a},\vec{b}}$. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02442.DegreeP4Group.orderOf_σ₄`,
  `Papers.arxiv_2403_02442.DegreeP4Group.natCard_zpowers_σ₄`,
  `Papers.arxiv_2403_02442.DegreeP4Group.normal_closure_σ₃_σ₄`,
  `Papers.arxiv_2403_02442.DegreeP4Group.natCard_closure_σ₃_σ₄`: order, normality, and
  cardinalities of $\langle \sigma_4 \rangle$ and $\langle \sigma_3, \sigma_4 \rangle$ in
  `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃`.
* `Papers.arxiv_2403_02442.natCard_zpowers_symm_σ₄`,
  `Papers.arxiv_2403_02442.natCard_zpowers_symm_σ₃`,
  `Papers.arxiv_2403_02442.normal_closure_symm_σ₃_σ₄`,
  `Papers.arxiv_2403_02442.natCard_closure_symm_σ₃_σ₄`,
  `Papers.arxiv_2403_02442.normal_closure_symm_σ₂_σ₃_σ₄`,
  `Papers.arxiv_2403_02442.natCard_closure_symm_σ₂_σ₃_σ₄`,
  `Papers.arxiv_2403_02442.closure_symm_σ₁_σ₂_σ₃_σ₄`: transport of subgroup normality,
  cardinalities, and generation along a group isomorphism `G ≃* DegreeP4Group`.

## Source correspondence

* `GaloisResearchPaper.tex`:
  * Section 1 (lines 51--58) and Section 3, equation (4) (lines 228--235): canonical central
    series $\{1\} \trianglelefteq \langle \sigma_4 \rangle \trianglelefteq
    \langle \sigma_3, \sigma_4 \rangle \trianglelefteq \langle \sigma_2, \sigma_3, \sigma_4
    \rangle \trianglelefteq G_{\vec{a},\vec{b}}$ and its subgroup cardinalities.

## Formalization Notes

None.
-/

public section

open IntermediateField

namespace Papers.arxiv_2403_02442

/-! ### 1. Subgroup Structure of `DegreeP4Group` -/

namespace DegreeP4Group

/-- For an odd prime $p$ and $a_1 b_3 = 0$, the central generator $\sigma_4$ has order $p$. -/
theorem orderOf_σ₄ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (hab : a₁ * b₃ = 0) : orderOf (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) = p := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  refine orderOf_eq_prime (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃) fun h1 ↦ ?_
  have heq : normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (0, 0, 0, 1) =
      normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (0, 0, 0, 0) := by
    simp [normalFormMap_def, h1]
  exact one_ne_zero (congrArg (fun x ↦ x.2.2.2) (normalFormMap_injective hp hab heq))

/-- For an odd prime $p$ and $a_1 b_3 = 0$, the central cyclic subgroup
$\langle \sigma_4 \rangle$ has cardinality $p$. -/
theorem natCard_zpowers_σ₄ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (hab : a₁ * b₃ = 0) : Nat.card (Subgroup.zpowers (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) = p := by
  rw [Nat.card_zpowers, orderOf_σ₄ hp hab]

/-- For an odd prime $p$ and $a_1 b_3 = 0$, the generator $\sigma_3$ has order $p$. -/
theorem orderOf_σ₃ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (hab : a₁ * b₃ = 0) : orderOf (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) = p := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  refine orderOf_eq_prime (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃) fun h1 ↦ ?_
  have heq : normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (0, 0, 1, 0) =
      normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (0, 0, 0, 0) := by
    simp [normalFormMap_def, h1]
  exact one_ne_zero (congrArg (fun x ↦ x.2.2.1) (normalFormMap_injective hp hab heq))

/-- The subgroup $\langle \sigma_3, \sigma_4 \rangle$ is normal in `DegreeP4Group`. -/
@[instance] theorem normal_closure_σ₃_σ₄ (p : ℕ) [Fact p.Prime] (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (Subgroup.closure {σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}).Normal := by
  let K₃₄ : Subgroup (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :=
    Subgroup.closure {σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}
  have hmem₃ : σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ ∈ K₃₄ := Subgroup.subset_closure (by simp)
  have hmem₄ : σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ ∈ K₃₄ := Subgroup.subset_closure (by simp)
  have hc₄ : ∀ x : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃,
      x * σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ = σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ * x :=
    fun x ↦ (Subgroup.mem_center_iff.mp (σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) x)
  have hconj_gen : ∀ j : Fin 4, ∀ m ∈ K₃₄,
      (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) * m *
        (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ ∈ K₃₄ := by
    intro j m hm
    induction hm using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · fin_cases j
        · change σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ ∈ K₃₄
          have h31 : σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
              (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ =
              σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val)⁻¹ := by
            have hpow_c : Commute (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
                ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val) :=
              Commute.pow_right (hc₄ (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) b₃.val
            have hc_inv : ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val)⁻¹ *
                (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ =
                (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ * ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val)⁻¹ :=
              hpow_c.inv_left.inv_right.symm.eq
            calc σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
                    (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹
                = (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ *
                    ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val)⁻¹) *
                    (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ := by
                    rw [σ₃_mul_σ₁, mul_inv_cancel_right]
              _ = σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
                    (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * (((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val)⁻¹ *
                      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹)) := by simp only [mul_assoc]
              _ = σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
                    (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ *
                      ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val)⁻¹)) := by rw [hc_inv]
              _ = _ := by rw [mul_inv_cancel_left]
          rw [h31]
          exact K₃₄.mul_mem hmem₃ (K₃₄.inv_mem (K₃₄.pow_mem hmem₄ _))
        · change σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ ∈ K₃₄
          rw [← σ₃_mul_σ₂, mul_inv_cancel_right]
          exact hmem₃
        · change σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ ∈ K₃₄
          rw [mul_inv_cancel_right]
          exact hmem₃
        · change σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ ∈ K₃₄
          rw [σ₄_mul_σ₃, mul_inv_cancel_right]
          exact hmem₃
      · rw [Set.mem_singleton_iff.mp hx, hc₄ (PresentedGroup.of j), mul_inv_cancel_right]
        exact hmem₄
    | one => simp [K₃₄.one_mem]
    | mul u v _ _ ihu ihv =>
      have hmul : (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) * (u * v) *
          (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ =
          ((PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) * u *
            (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹) *
          ((PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) * v *
            (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹) := by group
      rw [hmul]
      exact K₃₄.mul_mem ihu ihv
    | inv u _ ihu =>
      have hinv : (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) * u⁻¹ *
          (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ =
          ((PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) * u *
            (PresentedGroup.of j : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹)⁻¹ := by group
      rw [hinv]
      exact K₃₄.inv_mem ihu
  let H : Subgroup (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :=
    { carrier := { g | ∀ m ∈ K₃₄, g * m * g⁻¹ ∈ K₃₄ ∧ g⁻¹ * m * g ∈ K₃₄ }
      one_mem' := fun m hm ↦ by simpa using hm
      mul_mem' := fun {x y} hx hy m hm ↦ by
        refine ⟨?_, ?_⟩
        · have h1 := (hx _ (hy m hm).1).1
          simpa [mul_assoc] using h1
        · have h2 := (hy _ (hx m hm).2).2
          simpa [mul_inv_rev, mul_assoc] using h2
      inv_mem' := fun {x} hx m hm ↦ by simpa only [inv_inv, and_comm] using hx m hm }
  have hpow : ∀ (x : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃),
      (∀ u ∈ K₃₄, x * u * x⁻¹ ∈ K₃₄) → ∀ (k : ℕ) u, u ∈ K₃₄ → x ^ k * u * (x ^ k)⁻¹ ∈ K₃₄ := by
    intro x hx k
    induction k with
    | zero => intro u hu; simpa using hu
    | succ k ih =>
      intro u hu
      have heq : x ^ (k + 1) * u * (x ^ (k + 1))⁻¹ = x * (x ^ k * u * (x ^ k)⁻¹) * x⁻¹ := by group
      rw [heq]
      exact hx _ (ih u hu)
  have hH_gens : ∀ j : Fin 4, PresentedGroup.of j ∈ H := fun j m hm ↦ by
    have hp_prime : p.Prime := Fact.out
    fin_cases j
    · refine ⟨hconj_gen 0 m hm, ?_⟩
      have hord : (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p ^ 2) = 1 := by
        have hc : Commute ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val)
            ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val) :=
          Commute.pow_right (hc₄ _) _
        rw [sq, pow_mul, σ₁_pow_p, hc.mul_pow, ← pow_mul, mul_comm a₁.val p, pow_mul,
          σ₃_pow_p, one_pow, ← pow_mul, mul_comm b₁.val p, pow_mul, σ₄_pow_p, one_pow, mul_one]
      have hinv : (PresentedGroup.of 0 : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ =
          (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p ^ 2 - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← σ₁_def, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow 2 p hp_prime.pos), hord]
      change (PresentedGroup.of 0 : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ * m *
          ((PresentedGroup.of 0 : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹)⁻¹ ∈ K₃₄
      rw [hinv]
      exact hpow (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) (hconj_gen 0) (p ^ 2 - 1) m hm
    · refine ⟨hconj_gen 1 m hm, ?_⟩
      have hord : (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p ^ 2) = 1 := by
        rw [sq, pow_mul, σ₂_pow_p, ← pow_mul, mul_comm b₂.val p, pow_mul, σ₄_pow_p, one_pow]
      have hinv : (PresentedGroup.of 1 : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ =
          (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p ^ 2 - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← σ₂_def, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow 2 p hp_prime.pos), hord]
      change (PresentedGroup.of 1 : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ * m *
          ((PresentedGroup.of 1 : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹)⁻¹ ∈ K₃₄
      rw [hinv]
      exact hpow (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) (hconj_gen 1) (p ^ 2 - 1) m hm
    · exact ⟨hconj_gen 2 m hm, K₃₄.mul_mem (K₃₄.mul_mem (K₃₄.inv_mem hmem₃) hm) hmem₃⟩
    · exact ⟨hconj_gen 3 m hm, K₃₄.mul_mem (K₃₄.mul_mem (K₃₄.inv_mem hmem₄) hm) hmem₄⟩
  refine ⟨fun n hn g ↦ ?_⟩
  exact (PresentedGroup.generated_by _ H hH_gens g n hn).1

/-- For an odd prime $p$ and $a_1 b_3 = 0$, the normal subgroup
$\langle \sigma_3, \sigma_4 \rangle \le \text{DegreeP4Group}$ has cardinality $p^2$. -/
@[simp] theorem natCard_closure_σ₃_σ₄ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    Nat.card (Subgroup.closure {σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}) = p ^ 2 := by
  let K := Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
    σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}
  let e : DegreeP3Group p 0 b₂ ≃* K := degreeP3MulEquivClosureσ₂σ₃σ₄ hp hab
  let H : Subgroup K := Subgroup.closure {e (DegreeP3Group.σ₂ p 0 b₂), e (DegreeP3Group.σ₃ p 0 b₂)}
  have hH_card : Nat.card H = p ^ 2 := by
    have hmap : H = (Subgroup.closure {DegreeP3Group.σ₂ p 0 b₂, DegreeP3Group.σ₃ p 0 b₂}).map
        e.toMonoidHom := by
      rw [MonoidHom.map_closure, Set.image_pair]
      rfl
    rw [hmap]
    exact (Nat.card_congr (e.subgroupMap _).symm.toEquiv).trans
      (DegreeP3Group.natCard_closure_σ₂_σ₃ p 0 b₂)
  have hH_eq : H.map K.subtype =
      Subgroup.closure {σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, σ₄ p a₀ a₁ b₀ b₁ b₂ b₃} := by
    rw [MonoidHom.map_closure, Set.image_pair]
    change Subgroup.closure
      {(e (DegreeP3Group.σ₂ p 0 b₂) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃),
        (e (DegreeP3Group.σ₃ p 0 b₂) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)} = _
    rw [degreeP3MulEquivClosureσ₂σ₃σ₄_σ₂, degreeP3MulEquivClosureσ₂σ₃σ₄_σ₃]
  rw [← hH_eq]
  exact (Nat.card_congr (H.equivMapOfInjective K.subtype K.subtype_injective).symm.toEquiv).trans
    hH_card

end DegreeP4Group

/-! ### 2. Transporting `DegreeP4Group` Subgroups Along an Isomorphism -/

section IsoSubgroupHelpers

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}

omit [Fact p.Prime] in
/-- Mapping a two-element closure along a group isomorphism yields the closure of the image pair. -/
lemma map_closure_pair4 (e : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ ≃* G)
    (u v : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    (Subgroup.closure {u, v}).map e.toMonoidHom = Subgroup.closure {e u, e v} := by
  rw [MonoidHom.map_closure, Set.image_pair]
  rfl

omit [Fact p.Prime] in
/-- Mapping a three-element closure along a group isomorphism yields the closure of the image
triple. -/
lemma map_closure_triple4 (e : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ ≃* G)
    (u v w : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    (Subgroup.closure {u, v, w}).map e.toMonoidHom = Subgroup.closure {e u, e v, e w} := by
  rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_pair]
  rfl

/-- Under an isomorphism `φ : G ≃* DegreeP4Group`, the cyclic subgroup generated by `φ⁻¹ σ₄`
has cardinality `p`. -/
lemma natCard_zpowers_symm_σ₄ (hp : p ≠ 2) (hab : a₁ * b₃ = 0)
    (φ : G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    Nat.card (Subgroup.zpowers (φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃))) = p := by
  have heq : Subgroup.zpowers (φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) =
      (Subgroup.zpowers (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)).map φ.symm.toMonoidHom :=
    (MonoidHom.map_zpowers φ.symm.toMonoidHom (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)).symm
  rw [heq]
  exact (Nat.card_congr (φ.symm.subgroupMap _).symm.toEquiv).trans
    (DegreeP4Group.natCard_zpowers_σ₄ hp hab)

/-- Under an isomorphism `φ : G ≃* DegreeP4Group`, the cyclic subgroup generated by `φ⁻¹ σ₃`
has cardinality `p`. -/
lemma natCard_zpowers_symm_σ₃ (hp : p ≠ 2) (hab : a₁ * b₃ = 0)
    (φ : G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    Nat.card (Subgroup.zpowers (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))) = p := by
  have heq : Subgroup.zpowers (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) =
      (Subgroup.zpowers (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)).map φ.symm.toMonoidHom :=
    (MonoidHom.map_zpowers φ.symm.toMonoidHom (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)).symm
  rw [heq]
  refine (Nat.card_congr (φ.symm.subgroupMap _).symm.toEquiv).trans ?_
  rw [Nat.card_zpowers, DegreeP4Group.orderOf_σ₃ hp hab]

/-- Under an isomorphism `φ : G ≃* DegreeP4Group`, `⟨φ⁻¹ σ₃, φ⁻¹ σ₄⟩` is normal in `G`. -/
lemma normal_closure_symm_σ₃_σ₄ (φ : G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    (Subgroup.closure {φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃),
      φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)}).Normal := by
  rw [← map_closure_pair4 φ.symm]
  exact Subgroup.Normal.map (DegreeP4Group.normal_closure_σ₃_σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)
    φ.symm.toMonoidHom φ.symm.surjective

/-- Under an isomorphism `φ : G ≃* DegreeP4Group`, `⟨φ⁻¹ σ₃, φ⁻¹ σ₄⟩` has cardinality `p ^ 2`. -/
lemma natCard_closure_symm_σ₃_σ₄ (hp : p ≠ 2) (hab : a₁ * b₃ = 0)
    (φ : G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    Nat.card (Subgroup.closure {φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃),
      φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)}) = p ^ 2 := by
  rw [← map_closure_pair4 φ.symm]
  exact (Nat.card_congr (φ.symm.subgroupMap _).symm.toEquiv).trans
    (DegreeP4Group.natCard_closure_σ₃_σ₄ hp hab)

/-- Under an isomorphism `φ : G ≃* DegreeP4Group`, `⟨φ⁻¹ σ₂, φ⁻¹ σ₃, φ⁻¹ σ₄⟩` is normal in
`G`. -/
lemma normal_closure_symm_σ₂_σ₃_σ₄ (φ : G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    (Subgroup.closure {φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃),
      φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃),
      φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)}).Normal := by
  rw [← map_closure_triple4 φ.symm]
  exact Subgroup.Normal.map (DegreeP4Group.normal_closure_σ₂_σ₃_σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)
    φ.symm.toMonoidHom φ.symm.surjective

/-- Under an isomorphism `φ : G ≃* DegreeP4Group`, `⟨φ⁻¹ σ₂, φ⁻¹ σ₃, φ⁻¹ σ₄⟩` has cardinality
`p ^ 3`. -/
lemma natCard_closure_symm_σ₂_σ₃_σ₄ (hp : p ≠ 2) (hab : a₁ * b₃ = 0)
    (φ : G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    Nat.card (Subgroup.closure {φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃),
      φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃),
      φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)}) = p ^ 3 := by
  rw [← map_closure_triple4 φ.symm]
  exact (Nat.card_congr (φ.symm.subgroupMap _).symm.toEquiv).trans
    (DegreeP4Group.natCard_closure_σ₂_σ₃_σ₄ hp hab)

omit [Fact p.Prime] in
/-- The preimages `φ⁻¹ σ₁, φ⁻¹ σ₂, φ⁻¹ σ₃, φ⁻¹ σ₄` generate `G`. -/
lemma closure_symm_σ₁_σ₂_σ₃_σ₄ (φ : G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    Subgroup.closure
      {φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃), φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃),
       φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃), φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)} = ⊤ := by
  have himg : ({φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃), φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃),
      φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃), φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)} : Set G) =
      (φ.symm.toMonoidHom : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ → G) ''
        {.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃, .σ₂ p a₀ a₁ b₀ b₁ b₂ b₃,
         .σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, .σ₄ p a₀ a₁ b₀ b₁ b₂ b₃} := by
    simp [Set.image_insert_eq]
  rw [himg, ← MonoidHom.map_closure φ.symm.toMonoidHom, DegreeP4Group.closure_σ₁_σ₂_σ₃_σ₄,
    Subgroup.map_top_of_surjective _ φ.symm.surjective]

end IsoSubgroupHelpers

end Papers.arxiv_2403_02442
