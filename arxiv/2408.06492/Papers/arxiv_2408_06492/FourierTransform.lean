module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.Defs
public import Papers.arxiv_2408_06492.GoursatCounting
public import Papers.arxiv_2408_06492.HilbertSpaces
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.TriangularPoset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Moment Measures and Injective Character Limits

Moment measures $\mathbf{Moment}(F)$, their linear independence (`lem:momentindependence`), the
canonical trivial $p$-group `trivialX0 p`, and the injective homomorphism proportion limit
$|\mathrm{Inj}(F, (\mathbb{Q}_p / \mathbb{Z}_p)^k)| / |F|^k \to 1$ (`lem:injequation`) from
Sections 1.4, 3.1, and 3.5 of Nikita Lvov, *A Random Walk on the Category of Finite Abelian
$p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_06492.surjCard`, `Papers.arxiv_2408_06492.surjCard_pos_iff_le`,
  `Papers.arxiv_2408_06492.surjCard_self`, `Papers.arxiv_2408_06492.surjCard_eq_injCard`,
  `Papers.arxiv_2408_06492.trivialX0`, `Papers.arxiv_2408_06492.surjCard_trivialX0`.
* `Papers.arxiv_2408_06492.momentMeasure`,
  `Papers.arxiv_2408_06492.momentMeasure_eq_zero_of_not_le`,
  `Papers.arxiv_2408_06492.momentMeasure_self_pos`,
  `Papers.arxiv_2408_06492.momentMeasure_trivialX0`,
  `Papers.arxiv_2408_06492.linearIndependent_momentMeasure`.
* `Papers.arxiv_2408_06492.tendsto_injCard_div_pow`,
  `Papers.arxiv_2408_06492.tendsto_injCard_quot_div_pow`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`: Section 1.4, Section 3.1, `\label{lem:momentindependence}`
(L3740), and `\label{lem:injequation}` (L3958, L3975).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function MeasureTheory PaperLib Set
open scoped InnerProduct InnerProductSpace Topology

/-! ### 1. Moment Measures, Linear Independence, and Injective Character Limits -/

section MomentMeasures

/-- Number of surjective additive homomorphisms $|\mathrm{Sur}(G, F)|$ from `Group0 G` to
`Group0 F`. -/
noncomputable def surjCard (p : ℕ) (G F : X0 p) : ℕ :=
  Nat.card {f : Group0 G →+ Group0 F // Surjective f}

lemma surjCard_def (p : ℕ) (G F : X0 p) :
    surjCard p G F = Nat.card {f : Group0 G →+ Group0 F // Surjective f} := by rfl

/-- `0 < surjCard p G F` if and only if `F ≤ G` in `X0 p`. -/
theorem surjCard_pos_iff_le {p : ℕ} [Fact p.Prime] {G F : X0 p} :
    0 < surjCard p G F ↔ F ≤ G := by
  have : Finite (Group0 G →+ Group0 F) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [surjCard_def, Nat.card_pos_iff, x0_le_iff]
  exact ⟨fun ⟨⟨f, hf⟩, _⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨⟨f, hf⟩, inferInstance⟩⟩

/-- Every surjective endomorphism of `Group0 F` is an automorphism, so
`surjCard p F F = |Aut(Group0 F)|`. -/
theorem surjCard_self {p : ℕ} [Fact p.Prime] (F : X0 p) :
    surjCard p F F = Nat.card (Group0 F ≃+ Group0 F) := by
  rw [surjCard_def]
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ AddEquiv.ofBijective f
        ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, rfl⟩)
      invFun := fun e ↦ ⟨e.toAddMonoidHom, e.surjective⟩
      left_inv := fun _ ↦ Subtype.ext <| AddMonoidHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ AddEquiv.ext fun _ ↦ rfl }

/-- If `¬ (F ≤ G)` in `X0 p`, then `surjCard p G F = 0`. -/
theorem surjCard_eq_zero_of_not_le {p : ℕ} [Fact p.Prime] {G F : X0 p} (h : ¬ F ≤ G) :
    surjCard p G F = 0 := by
  by_contra hne
  exact h (surjCard_pos_iff_le.mp (Nat.pos_of_ne_zero hne))

/-- Pontryagin duality identification $|\mathrm{Sur}(G, F)| = |\mathrm{Inj}(F, G)|$ on `X0 p`. -/
theorem surjCard_eq_injCard {p : ℕ} [Fact p.Prime] (G F : X0 p) :
    surjCard p G F = Nat.card {g : Group0 F →+ Group0 G // Injective g} := by
  rw [surjCard_def]
  exact natCard_surj_eq_natCard_inj (isAddPGroup_group0 G) (isAddPGroup_group0 F)

/-- Canonical trivial group class in `X0 p` (size $p^0 = 1$). -/
def trivialX0 (p : ℕ) : X0 p := default

lemma trivialX0_def (p : ℕ) : trivialX0 p = (default : X0 p) := by rfl

private lemma subsingleton_group0_trivialX0 (p : ℕ) : Subsingleton (Group0 (trivialX0 p)) := by
  refine ⟨fun a b ↦ ?_⟩
  ext i
  have hpart : (trivialX0 p).part.1 = 0 := rfl
  have hsum : (trivialX0 p).part.2.parts.sum = 0 := by
    rw [(trivialX0 p).part.2.parts_sum, hpart]
  have hlen : ((trivialX0 p).part.2.parts.sort (· ≥ ·)).length = 0 := by
    by_contra hne
    have h0 : 0 < ((trivialX0 p).part.2.parts.sort (· ≥ ·)).length := Nat.pos_of_ne_zero hne
    let a0 := ((trivialX0 p).part.2.parts.sort (· ≥ ·)).get ⟨0, h0⟩
    have ha0_mem : a0 ∈ (trivialX0 p).part.2.parts :=
      (Multiset.mem_sort (· ≥ ·)).mp (List.get_mem _ ⟨0, h0⟩)
    have ha0_pos : 0 < a0 := (trivialX0 p).part.2.parts_pos ha0_mem
    have hle : a0 ≤ (trivialX0 p).part.2.parts.sum := Multiset.le_sum_of_mem ha0_mem
    omega
  exact Fin.elim0 (Fin.cast hlen i)

/-- Every finite abelian $p$-group has a unique surjection onto `trivialX0 p`. -/
@[simp, grind =]
theorem surjCard_trivialX0 (p : ℕ) (G : X0 p) : surjCard p G (trivialX0 p) = 1 := by
  have : Subsingleton (Group0 (trivialX0 p)) := subsingleton_group0_trivialX0 p
  have : Unique {f : Group0 G →+ Group0 (trivialX0 p) // Surjective f} :=
    { default := ⟨0, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
      uniq := fun ⟨f, _⟩ ↦ Subtype.ext <| AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _ }
  rw [surjCard_def, Nat.card_unique]

/-- The moment measure $\mathbf{Moment}(F)(G) = |\mathrm{Sur}(G, F)|\,\mu_0(G)$ on `X0 p`. -/
noncomputable def momentMeasure (p : ℕ) [Fact p.Prime] (F G : X0 p) : ℝ :=
  (surjCard p G F : ℝ) * mu0 p G

lemma momentMeasure_def (p : ℕ) [Fact p.Prime] (F : X0 p) :
    momentMeasure p F = fun G ↦ (surjCard p G F : ℝ) * mu0 p G := by rfl

@[simp, grind =]
lemma momentMeasure_apply (p : ℕ) [Fact p.Prime] (F G : X0 p) :
    momentMeasure p F G = (surjCard p G F : ℝ) * mu0 p G := by rfl

/-- Nonnegativity of `momentMeasure`. -/
theorem momentMeasure_nonneg {p : ℕ} [Fact p.Prime] (F G : X0 p) :
    0 ≤ momentMeasure p F G :=
  mul_nonneg (Nat.cast_nonneg _) (mu0_pos G).le

/-- Upper-triangular support of `momentMeasure`: if `¬ (F ≤ G)`, then `momentMeasure p F G = 0`. -/
theorem momentMeasure_eq_zero_of_not_le {p : ℕ} [Fact p.Prime] {F G : X0 p} (h : ¬ F ≤ G) :
    momentMeasure p F G = 0 := by
  rw [momentMeasure_apply, surjCard_eq_zero_of_not_le h, Nat.cast_zero, zero_mul]

/-- Strict positivity on the diagonal: `0 < momentMeasure p F F`. -/
theorem momentMeasure_self_pos {p : ℕ} [Fact p.Prime] (F : X0 p) :
    0 < momentMeasure p F F := by
  rw [momentMeasure_apply, surjCard_self]
  exact mul_pos (Nat.cast_pos.mpr (AddCommGroup.natCard_addAut_pos _)) (mu0_pos F)

/-- `momentMeasure p (trivialX0 p)` equals `mu0 p`. -/
theorem momentMeasure_trivialX0 (p : ℕ) [Fact p.Prime] (G : X0 p) :
    momentMeasure p (trivialX0 p) G = mu0 p G := by
  rw [momentMeasure_apply, surjCard_trivialX0, Nat.cast_one, one_mul]

/-- Linear independence of the moment measures $\mathbf{Moment}(F)$ (`lem:momentindependence`). -/
theorem linearIndependent_momentMeasure (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℝ (momentMeasure p) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl_ne
  obtain ⟨m, hm_min⟩ := l.support.exists_minimal (Finsupp.support_nonempty_iff.mpr hl_ne)
  have heval : (Finsupp.linearCombination ℝ (momentMeasure p) l) m = 0 := congr_fun hl m
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at heval
  have hsingle : (∑ F ∈ l.support, (l F • momentMeasure p F) m) =
      l m * momentMeasure p m m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro F hF hFm
      rw [Pi.smul_apply, smul_eq_mul]
      have hnot : ¬ F ≤ m := fun hle ↦ hFm (le_antisymm hle (hm_min.2 hF hle))
      rw [momentMeasure_eq_zero_of_not_le hnot, mul_zero]
    · intro hnot; exact absurd hm_min.1 hnot
  rw [hsingle, mul_eq_zero] at heval
  exact (Finsupp.mem_support_iff.mp hm_min.1)
    (heval.resolve_right (momentMeasure_self_pos m).ne')

/-- For every finite abelian $p$-group `Group0 F`, the fraction of homomorphisms
$\mathrm{Group0}\,F \to (\mathbb{Q}_p / \mathbb{Z}_p)^k$ that are injective tends to $1$ as
$k \to \infty$ (`lem:injequation`). -/
theorem tendsto_injCard_div_pow {p : ℕ} [Fact p.Prime] (F : X0 p) :
    Tendsto
      (fun k : ℕ ↦
        (Nat.card {f : Group0 F →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
          (Nat.card (Group0 F) : ℝ) ^ k)
      atTop (𝓝 1) := by
  classical
  have hp : p.Prime := Fact.out
  let Hom := fun k : ℕ ↦ Group0 F →+ (Fin k → QpModZp p)
  let hhom_eqv : ∀ k : ℕ, Hom k ≃ (Fin k → (Group0 F →+ QpModZp p)) := fun k ↦
    { toFun := fun f i ↦
        { toFun := fun g ↦ f g i, map_zero' := by simp, map_add' := fun a b ↦ by simp }
      invFun := fun h ↦
        { toFun := fun g i ↦ h i g
          map_zero' := funext fun i ↦ map_zero (h i)
          map_add' := fun a b ↦ funext fun i ↦ map_add (h i) a b }
      left_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl }
  have hfin_dual : Finite (Group0 F →+ QpModZp p) :=
    Finite.of_equiv _ (group0SelfPairing F).toEquiv
  have hfin_hom : ∀ k : ℕ, Finite (Hom k) := fun k ↦
    Finite.of_equiv _ (hhom_eqv k).symm
  have hcard_hom : ∀ k : ℕ, Nat.card (Hom k) = (Nat.card (Group0 F)) ^ k := fun k ↦ by
    rw [Nat.card_congr (hhom_eqv k), Nat.card_pi, Finset.prod_const, Finset.card_fin,
      natCard_addMonoidHom_qpModZp (Group0 F) (isAddPGroup_group0 F)]
  have hbad_char : ∀ x : Group0 F, x ≠ 0 →
      p * Nat.card {χ : Group0 F →+ QpModZp p // χ x = 0} ≤ Nat.card (Group0 F) := by
    intro x hx
    have hker_eqv : {χ : Group0 F →+ QpModZp p // χ x = 0} ≃ ↥(group0SelfPairing F x).ker :=
      { toFun := fun ⟨χ, hχ⟩ ↦ ⟨(group0SelfPairing F).symm χ, by
          rw [AddMonoidHom.mem_ker, ← group0SelfPairing_symm_apply_eq,
            AddEquiv.apply_symm_apply, hχ]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨group0SelfPairing F y, by
          rwa [AddMonoidHom.mem_ker, ← group0SelfPairing_symm_apply_eq] at hy⟩
        left_inv := fun ⟨χ, _⟩ ↦ Subtype.ext ((group0SelfPairing F).apply_symm_apply χ)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext ((group0SelfPairing F).symm_apply_apply y) }
    obtain ⟨eQ⟩ := nonempty_ker_selfPairing_addEquiv_quot F x
    have hidx : Nat.card {χ : Group0 F →+ QpModZp p // χ x = 0} * addOrderOf x =
        Nat.card (Group0 F) := by
      have hz : Nat.card (AddSubgroup.zmultiples x) = addOrderOf x := by
        rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples]
      rw [Nat.card_congr hker_eqv, Nat.card_congr eQ.toEquiv, ← hz]
      exact (AddSubgroup.zmultiples x).index_mul_card
    obtain ⟨m, hm⟩ := isAddPGroup_group0 F x
    have hdvd_pow : addOrderOf x ∣ p ^ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm
    have hord_ne1 : addOrderOf x ≠ 1 := fun h1 ↦ hx (AddMonoid.addOrderOf_eq_one_iff.mp h1)
    have hp_dvd : p ∣ addOrderOf x := by
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pow
      have hj0 : j ≠ 0 := fun h0 ↦ hord_ne1 (by simpa [h0] using hj)
      rw [hj]
      exact dvd_pow_self p hj0
    calc p * Nat.card {χ : Group0 F →+ QpModZp p // χ x = 0}
        ≤ addOrderOf x * Nat.card {χ : Group0 F →+ QpModZp p // χ x = 0} :=
          Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by
            have := hidx
            rw [h0, mul_zero] at this
            rw [natCard_group0 hp F] at this
            exact pow_ne_zero _ hp.ne_zero this.symm) hp_dvd)
      _ = Nat.card (Group0 F) := by rw [mul_comm, hidx]
  have hbad_hom : ∀ (k : ℕ) (x : Group0 F), x ≠ 0 →
      (Nat.card {f : Hom k // f x = 0} : ℝ) ≤
        (Nat.card (Group0 F) : ℝ) ^ k * ((p : ℝ)⁻¹) ^ k := fun k x hx ↦ by
    have heqv : {f : Hom k // f x = 0} ≃ (Fin k → {χ : Group0 F →+ QpModZp p // χ x = 0}) :=
      { toFun := fun ⟨f, hfx⟩ i ↦
          ⟨(hhom_eqv k f) i, show (hhom_eqv k f i) x = 0 from congr_fun hfx i⟩
        invFun := fun h ↦ ⟨(hhom_eqv k).symm (fun i ↦ (h i).1),
          funext fun i ↦ show (h i).1 x = (0 : Fin k → QpModZp p) i from (h i).2⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext ((hhom_eqv k).symm_apply_apply f)
        right_inv := fun h ↦ funext fun i ↦ Subtype.ext (by
          change ((hhom_eqv k ((hhom_eqv k).symm (fun j ↦ (h j).1))) i) = (h i).1
          rw [(hhom_eqv k).apply_symm_apply]) }
    rw [Nat.card_congr heqv, Nat.card_pi, Finset.prod_const, Finset.card_fin, Nat.cast_pow]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hle_real : (Nat.card {χ : Group0 F →+ QpModZp p // χ x = 0} : ℝ) ≤
        (Nat.card (Group0 F) : ℝ) * (p : ℝ)⁻¹ := by
      have hnat : (p : ℝ) * (Nat.card {χ : Group0 F →+ QpModZp p // χ x = 0} : ℝ) ≤
          (Nat.card (Group0 F) : ℝ) := by exact_mod_cast hbad_char x hx
      rw [← div_eq_mul_inv, le_div_iff₀ hp_pos, mul_comm]
      exact hnat
    calc (Nat.card {χ : Group0 F →+ QpModZp p // χ x = 0} : ℝ) ^ k
        ≤ ((Nat.card (Group0 F) : ℝ) * (p : ℝ)⁻¹) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hle_real k
      _ = (Nat.card (Group0 F) : ℝ) ^ k * ((p : ℝ)⁻¹) ^ k := mul_pow _ _ k
  have hcard_pos : (0 : ℝ) < (Nat.card (Group0 F) : ℝ) := by
    rw [natCard_group0 hp F, Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr hp.pos) _
  have hlower : ∀ k : ℕ, 1 - (Nat.card (Group0 F) : ℝ) * ((p : ℝ)⁻¹) ^ k ≤
      (Nat.card {f : Hom k // Injective f} : ℝ) / (Nat.card (Group0 F) : ℝ) ^ k := fun k ↦ by
    have := hfin_hom k
    let _ := Fintype.ofFinite (Hom k)
    let NonInj := {f : Hom k // ¬ Injective f}
    have hpart : Nat.card {f : Hom k // Injective f} + Nat.card NonInj =
        (Nat.card (Group0 F)) ^ k := by
      rw [← hcard_hom k, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
      have := Fintype.card_subtype_compl (fun f : Hom k ↦ Injective f)
      have := Fintype.card_subtype_le (fun f : Hom k ↦ Injective f)
      dsimp only [NonInj]; omega
    have hnoninj_le : (Nat.card NonInj : ℝ) ≤
        (Nat.card (Group0 F) : ℝ) * ((Nat.card (Group0 F) : ℝ) ^ k * ((p : ℝ)⁻¹) ^ k) := by
      let S := (Finset.univ.filter fun f : Hom k ↦ ¬ Injective f)
      have hS_sub : S ⊆ (Finset.univ.erase (0 : Group0 F)).biUnion
          (fun x ↦ Finset.univ.filter fun f : Hom k ↦ f x = 0) := by
        intro f hf
        have hni : ¬ Injective f := (Finset.mem_filter.mp hf).2
        rw [injective_iff_map_eq_zero] at hni
        push Not at hni
        obtain ⟨x, hfx, hx0⟩ := hni
        exact Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfx⟩⟩
      have hS_card : Nat.card NonInj ≤
          ∑ x ∈ Finset.univ.erase (0 : Group0 F), Nat.card {f : Hom k // f x = 0} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine (Finset.card_le_card hS_sub).trans ((Finset.card_biUnion_le).trans ?_)
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hS_real : (Nat.card NonInj : ℝ) ≤
          ∑ x ∈ Finset.univ.erase (0 : Group0 F), (Nat.card {f : Hom k // f x = 0} : ℝ) := by
        exact_mod_cast hS_card
      refine hS_real.trans ?_
      calc ∑ x ∈ Finset.univ.erase (0 : Group0 F), (Nat.card {f : Hom k // f x = 0} : ℝ)
          ≤ ∑ _x ∈ Finset.univ.erase (0 : Group0 F),
              ((Nat.card (Group0 F) : ℝ) ^ k * ((p : ℝ)⁻¹) ^ k) :=
            Finset.sum_le_sum fun x hx ↦ hbad_hom k x (Finset.mem_erase.mp hx).1
        _ = ((Finset.univ.erase (0 : Group0 F)).card : ℝ) *
              ((Nat.card (Group0 F) : ℝ) ^ k * ((p : ℝ)⁻¹) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.card (Group0 F) : ℝ) *
              ((Nat.card (Group0 F) : ℝ) ^ k * ((p : ℝ)⁻¹) ^ k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle_card : (Finset.univ.erase (0 : Group0 F)).card ≤ Nat.card (Group0 F) := by
              rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
              exact Finset.card_le_card (Finset.erase_subset _ _)
            exact_mod_cast hle_card
    have hpow_pos : (0 : ℝ) < (Nat.card (Group0 F) : ℝ) ^ k := pow_pos hcard_pos k
    have hsum_real : (Nat.card {f : Hom k // Injective f} : ℝ) + (Nat.card NonInj : ℝ) =
        (Nat.card (Group0 F) : ℝ) ^ k := by exact_mod_cast hpart
    rw [sub_le_comm, one_sub_div hpow_pos.ne', div_le_iff₀ hpow_pos]
    nlinarith
  have hupper : ∀ k : ℕ, (Nat.card {f : Hom k // Injective f} : ℝ) /
      (Nat.card (Group0 F) : ℝ) ^ k ≤ 1 := fun k ↦ by
    have := hfin_hom k
    have hpow_pos : (0 : ℝ) < (Nat.card (Group0 F) : ℝ) ^ k := pow_pos hcard_pos k
    rw [div_le_one hpow_pos, ← Nat.cast_pow, ← hcard_hom k]
    exact Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have hlim_low : Tendsto (fun k : ℕ ↦ 1 - (Nat.card (Group0 F) : ℝ) * ((p : ℝ)⁻¹) ^ k)
      atTop (𝓝 1) := by
    have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_lt).const_mul
      (Nat.card (Group0 F) : ℝ)).const_sub 1
    simpa only [mul_zero, sub_zero] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hlower hupper

/-- Quotient version of `lem:injequation`: for any injection `α : Group0 B →+ Group0 G`,
the injective fraction on `Group0 G ⧸ α.1.range` tends to $1$ as $k \to \infty$. -/
theorem tendsto_injCard_quot_div_pow {p : ℕ} [Fact p.Prime] (B G : X0 p)
    (α : {α : Group0 B →+ Group0 G // Injective α}) :
    Tendsto
      (fun k : ℕ ↦
        (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
          (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k)
      atTop (𝓝 1) := by
  let Q := Group0 G ⧸ α.1.range
  have hQ : IsAddPGroup p Q := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨m, hm⟩ := isAddPGroup_group0 G x
    exact ⟨m, by rw [← QuotientAddGroup.mk_nsmul, hm, QuotientAddGroup.mk_zero]⟩
  obtain ⟨e⟩ := nonempty_addEquiv_group0_classOf0 p Q hQ
  have hcongr : ∀ k : ℕ,
      Nat.card {f : Q →+ (Fin k → QpModZp p) // Injective f} =
        Nat.card {f : Group0 (classOf0 p Q hQ) →+ (Fin k → QpModZp p) // Injective f} := fun k ↦
    Nat.card_congr
      { toFun := fun ⟨f, hf⟩ ↦ ⟨f.comp e.toAddMonoidHom, hf.comp e.injective⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g.comp e.symm.toAddMonoidHom, hg.comp e.symm.injective⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| AddMonoidHom.ext fun x ↦ by simp
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext <| AddMonoidHom.ext fun x ↦ by simp }
  have hcard : Nat.card Q = Nat.card (Group0 (classOf0 p Q hQ)) := Nat.card_congr e.toEquiv.symm
  refine (tendsto_injCard_div_pow (classOf0 p Q hQ)).congr fun k ↦ ?_
  change _ = (Nat.card {f : Q →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
    (Nat.card Q : ℝ) ^ k
  rw [hcongr k, hcard]

end MomentMeasures

/-! ### 2. Moment Normalization, Curious Formula on `X0 p`, and $L^2^*$ Moment Vectors -/

section CuriousFormulaAndMoments

private lemma index_map_addEquiv' {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (K : AddSubgroup G) : (K.map e.toAddMonoidHom).index = K.index := by
  let q : (G ⧸ K) ≃+ (H ⧸ K.map e.toAddMonoidHom) :=
    { toFun := QuotientAddGroup.lift K ((QuotientAddGroup.mk' _).comp e.toAddMonoidHom)
        fun g hg ↦ by
          simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          exact ⟨g, hg, rfl⟩
      invFun := QuotientAddGroup.lift (K.map e.toAddMonoidHom)
        ((QuotientAddGroup.mk' K).comp e.symm.toAddMonoidHom) fun h hh ↦ by
          simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          rcases hh with ⟨g, hg, rfl⟩
          simpa using hg
      left_inv := fun x ↦ by
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
        change QuotientAddGroup.mk (e.symm (e g)) = QuotientAddGroup.mk g
        simp
      right_inv := fun y ↦ by
        obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective y
        change QuotientAddGroup.mk (e (e.symm h)) = QuotientAddGroup.mk h
        simp
      map_add' := map_add _ }
  exact (Nat.card_congr q.toEquiv).symm

private lemma ker_addEquiv_freeInt {p : ℕ} [Fact p.Prime] (N : ℕ) (B : X0 p)
    (ψ : (Fin N → ℤ) →+ Group0 B) : Nonempty (↥ψ.ker ≃+ (Fin N → ℤ)) := by
  have hp : p.Prime := Fact.out
  let b : ℕ := B.part.1
  have hcard : Nat.card (Group0 B) = p ^ b := natCard_group0 hp B
  have hpv : ∀ v : Fin N → ℤ, ((p : ℤ) ^ b) • v ∈ ψ.ker := fun v ↦ by
    rw [AddMonoidHom.mem_ker, map_zsmul, ← Int.natCast_pow, natCast_zsmul, ← hcard,
      card_nsmul_eq_zero']
  let inc : (Fin N → ℤ) →ₗ[ℤ] ψ.ker.toIntSubmodule :=
    { toFun := fun v ↦ ⟨((p : ℤ) ^ b) • v, hpv v⟩
      map_add' := fun u v ↦ Subtype.ext (smul_add _ u v)
      map_smul' := fun c v ↦ Subtype.ext (smul_comm _ c v) }
  have hpz : (p : ℤ) ^ b ≠ 0 := pow_ne_zero b (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hinc_inj : Injective inc := fun u v h ↦ funext fun i ↦
    mul_left_cancel₀ hpz (congr_fun (congr_arg Subtype.val h) i)
  let bStd := Pi.basisFun ℤ (Fin N)
  obtain ⟨n, bK⟩ := Submodule.basisOfPid bStd ψ.ker.toIntSubmodule
  have : Module.Free ℤ ψ.ker.toIntSubmodule := Module.Free.of_basis bK
  have : Module.Finite ℤ ψ.ker.toIntSubmodule := Module.Finite.of_basis bK
  have hn_eq : Module.finrank ℤ ψ.ker.toIntSubmodule = n := by
    rw [Module.finrank_eq_card_basis bK, Fintype.card_fin]
  have hN_eq : Module.finrank ℤ (Fin N → ℤ) = N := by
    rw [Module.finrank_eq_card_basis bStd, Fintype.card_fin]
  have hnN : n = N := le_antisymm
    (hn_eq ▸
      (LinearMap.finrank_le_finrank_of_injective ψ.ker.toIntSubmodule.subtype_injective).trans
        hN_eq.le)
    (hN_eq ▸ (LinearMap.finrank_le_finrank_of_injective hinc_inj).trans hn_eq.le)
  exact ⟨(bK.reindex (finCongr hnN)).equivFun.toAddEquiv⟩

private lemma natCard_surj_free_pair_eq {p : ℕ} [Fact p.Prime] (N m : ℕ) (B : X0 p) :
    Nat.card (Σ K : {K : AddSubgroup (Fin N → ℤ) // K.index = p ^ (B.part.1 + m)},
        {φ : ((Fin N → ℤ) ⧸ K.1) →+ Group0 B // Surjective φ}) =
      Nat.card {ψ : (Fin N → ℤ) →+ Group0 B // Surjective ψ} *
        Nat.card {L : AddSubgroup (Fin N → ℤ) // L.index = p ^ m} := by
  have hp : p.Prime := Fact.out
  let b := B.part.1
  have hcardB : Nat.card (Group0 B) = p ^ b := natCard_group0 hp B
  have hpb_pos : 0 < p ^ b := pow_pos hp.pos b
  have hsub_index : ∀ (K : AddSubgroup (Fin N → ℤ)) (φ : ((Fin N → ℤ) ⧸ K) →+ Group0 B),
      Surjective φ → (K.comap (φ.comp (QuotientAddGroup.mk' K)).ker.subtype).index =
        Nat.card φ.ker := fun K φ hφ ↦ by
    let ψ := φ.comp (QuotientAddGroup.mk' K)
    let L := K.comap ψ.ker.subtype
    let fK : ψ.ker →+ φ.ker :=
      { toFun := fun x ↦ ⟨QuotientAddGroup.mk' K x.1, x.2⟩
        map_zero' := Subtype.ext (map_zero (QuotientAddGroup.mk' K))
        map_add' := fun a b ↦ Subtype.ext (map_add (QuotientAddGroup.mk' K) a.1 b.1) }
    let q : (ψ.ker ⧸ L) ≃+ φ.ker :=
      { toFun := QuotientAddGroup.lift L fK fun x hx ↦ by
          rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
          exact (QuotientAddGroup.eq_zero_iff x.1).mpr hx
        invFun := fun y ↦ QuotientAddGroup.mk ⟨(QuotientAddGroup.mk'_surjective K y.1).choose, by
          change φ (QuotientAddGroup.mk' K _) = 0
          rw [(QuotientAddGroup.mk'_surjective K y.1).choose_spec]
          exact y.2⟩
        left_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
          change QuotientAddGroup.mk _ = QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
          have hs := (QuotientAddGroup.mk'_surjective K (QuotientAddGroup.mk' K x.1)).choose_spec
          change QuotientAddGroup.mk _ = QuotientAddGroup.mk x.1 at hs
          rw [QuotientAddGroup.eq] at hs
          exact hs
        right_inv := fun ⟨q, hq⟩ ↦ by
          ext
          exact (QuotientAddGroup.mk'_surjective K q).choose_spec
        map_add' := map_add _ }
    exact Nat.card_congr q.toEquiv
  have hker_index : ∀ (K : AddSubgroup (Fin N → ℤ)) (φ : ((Fin N → ℤ) ⧸ K) →+ Group0 B),
      Surjective φ → K.index = p ^ b * Nat.card φ.ker := fun K φ hφ ↦ by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
    have hind : φ.ker.index = p ^ b := hq.trans hcardB
    change Nat.card ((Fin N → ℤ) ⧸ K) = p ^ b * Nat.card φ.ker
    rw [← hind]
    exact φ.ker.index_mul_card.symm
  let eqv : (Σ K : {K : AddSubgroup (Fin N → ℤ) // K.index = p ^ (b + m)},
        {φ : ((Fin N → ℤ) ⧸ K.1) →+ Group0 B // Surjective φ}) ≃
      (Σ ψ : {ψ : (Fin N → ℤ) →+ Group0 B // Surjective ψ},
        {L : AddSubgroup ψ.1.ker // L.index = p ^ m}) :=
    { toFun := fun ⟨⟨K, hK⟩, ⟨φ, hφ⟩⟩ ↦
        let ψ : (Fin N → ℤ) →+ Group0 B := φ.comp (QuotientAddGroup.mk' K)
        have hidx : (K.comap ψ.ker.subtype).index = p ^ m := by
          have h1 := hsub_index K φ hφ
          have h2 := hker_index K φ hφ
          rw [hK, pow_add, ← h1] at h2
          exact (Nat.eq_of_mul_eq_mul_left hpb_pos h2).symm
        ⟨⟨ψ, hφ.comp (QuotientAddGroup.mk'_surjective K)⟩, ⟨K.comap ψ.ker.subtype, hidx⟩⟩
      invFun := fun ⟨⟨ψ, hψ⟩, ⟨L, hL⟩⟩ ↦
        let K := L.map ψ.ker.subtype
        have hK_le : K ≤ ψ.ker := by
          rintro x ⟨⟨y, hy⟩, _, rfl⟩; exact hy
        let φ : ((Fin N → ℤ) ⧸ K) →+ Group0 B := QuotientAddGroup.lift K ψ fun _ hx ↦ hK_le hx
        have hφ : Surjective φ := fun z ↦ let ⟨x, hx⟩ := hψ z; ⟨QuotientAddGroup.mk x, hx⟩
        have hsub : K.comap ψ.ker.subtype = L := by
          ext ⟨x, hx⟩
          simp only [AddSubgroup.mem_comap, K, AddSubgroup.mem_map, AddSubgroup.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← show y = ⟨x, hx⟩ from Subtype.ext hyx],
            fun hxL ↦ ⟨⟨x, hx⟩, hxL, rfl⟩⟩
        have hK_idx : K.index = p ^ (b + m) := by
          have h1 := hsub_index K φ hφ
          have h2 := hker_index K φ hφ
          have hφ_eq : φ.comp (QuotientAddGroup.mk' K) = ψ := AddMonoidHom.ext fun _ ↦ rfl
          rw [hφ_eq, hsub, hL] at h1
          rw [h2, ← h1, pow_add]
        ⟨⟨K, hK_idx⟩, ⟨φ, hφ⟩⟩
      left_inv := fun ⟨⟨K, hK⟩, ⟨φ, hφ⟩⟩ ↦ by
        have hK_le : K ≤ (φ.comp (QuotientAddGroup.mk' K)).ker := fun x hx ↦ by
          change φ (QuotientAddGroup.mk' K x) = 0
          rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]
        have hK_eq : (K.comap (φ.comp (QuotientAddGroup.mk' K)).ker.subtype).map
            (φ.comp (QuotientAddGroup.mk' K)).ker.subtype = K := by
          ext x
          simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hK_le hx⟩, hx, rfl⟩⟩
        dsimp only
        refine Sigma.ext (Subtype.ext hK_eq) ?_
        dsimp only
        have hsubst : ∀ {K' : AddSubgroup (Fin N → ℤ)} (hK'_eq : K' = K)
            (hK'_le : ∀ x ∈ K', (φ.comp (QuotientAddGroup.mk' K)) x = 0)
            (hs' : Surjective (QuotientAddGroup.lift K' (φ.comp (QuotientAddGroup.mk' K))
              hK'_le)),
            HEq (⟨QuotientAddGroup.lift K' (φ.comp (QuotientAddGroup.mk' K)) hK'_le, hs'⟩ :
                {ψ : ((Fin N → ℤ) ⧸ K') →+ Group0 B // Surjective ψ})
              (⟨φ, hφ⟩ : {ψ : ((Fin N → ℤ) ⧸ K) →+ Group0 B // Surjective ψ}) := by
          rintro K' rfl hK'_le hs'
          rw [heq_iff_eq]
          exact Subtype.ext (AddMonoidHom.ext fun q ↦ by
            obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
            rfl)
        exact hsubst hK_eq _ _
      right_inv := fun ⟨⟨ψ, hψ⟩, ⟨L, hL⟩⟩ ↦ by
        have hK_le : L.map ψ.ker.subtype ≤ ψ.ker := by
          rintro x ⟨⟨y, hy⟩, _, rfl⟩; exact hy
        have hsub : (L.map ψ.ker.subtype).comap ψ.ker.subtype = L := by
          ext ⟨x, hx⟩
          simp only [AddSubgroup.mem_comap, AddSubgroup.mem_map, AddSubgroup.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← show y = ⟨x, hx⟩ from Subtype.ext hyx],
            fun hxL ↦ ⟨⟨x, hx⟩, hxL, rfl⟩⟩
        have hψ_eq : (QuotientAddGroup.lift (L.map ψ.ker.subtype) ψ
              fun _ hx ↦ hK_le hx).comp
            (QuotientAddGroup.mk' (L.map ψ.ker.subtype)) = ψ :=
          AddMonoidHom.ext fun _ ↦ rfl
        dsimp only
        refine Sigma.ext (Subtype.ext hψ_eq) ?_
        dsimp only
        have hsubst : ∀ {ψ' : (Fin N → ℤ) →+ Group0 B} (hψ'_eq : ψ' = ψ)
            (L' : {L : AddSubgroup ψ'.ker // L.index = p ^ m})
            (hL' : ∀ x hx' hx, (⟨x, hx'⟩ : ψ'.ker) ∈ L'.1 ↔ (⟨x, hx⟩ : ψ.ker) ∈ L),
            HEq L' (⟨L, hL⟩ : {L : AddSubgroup ψ.ker // L.index = p ^ m}) := by
          rintro ψ' rfl ⟨L', hL'idx⟩ hL'
          rw [heq_iff_eq]
          exact Subtype.ext (AddSubgroup.ext fun ⟨x, hx⟩ ↦ hL' x hx hx)
        refine hsubst hψ_eq _ fun x hx' hx ↦ ?_
        simp only [AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
        change (⟨x, hx⟩ : ψ.ker) ∈ (L.map ψ.ker.subtype).comap ψ.ker.subtype ↔ _
        rw [hsub] }
  let subEqv : ∀ ψ : {ψ : (Fin N → ℤ) →+ Group0 B // Surjective ψ},
      {L : AddSubgroup ψ.1.ker // L.index = p ^ m} ≃
        {L : AddSubgroup (Fin N → ℤ) // L.index = p ^ m} := fun ψ ↦
    let e : ↥ψ.1.ker ≃+ (Fin N → ℤ) := (ker_addEquiv_freeInt N B ψ.1).some
    { toFun := fun ⟨L, hL⟩ ↦ ⟨L.map e.toAddMonoidHom, (index_map_addEquiv' e L).trans hL⟩
      invFun := fun ⟨K, hK⟩ ↦
        ⟨K.map e.symm.toAddMonoidHom, (index_map_addEquiv' e.symm K).trans hK⟩
      left_inv := fun ⟨L, _⟩ ↦ Subtype.ext <| by
        ext x
        simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
        exact ⟨fun ⟨_, ⟨x', hx', h1⟩, h2⟩ ↦ (e.symm_apply_apply x' ▸ h1 ▸ h2) ▸ hx',
          fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext <| by
        ext y
        simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
        exact ⟨fun ⟨_, ⟨y', hy', h1⟩, h2⟩ ↦ (e.apply_symm_apply y' ▸ h1 ▸ h2) ▸ hy',
          fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩ }
  have hfib_card : ∀ ψ : {ψ : (Fin N → ℤ) →+ Group0 B // Surjective ψ},
      Nat.card {L : AddSubgroup ψ.1.ker // L.index = p ^ m} =
        Nat.card {L : AddSubgroup (Fin N → ℤ) // L.index = p ^ m} := fun ψ ↦
    Nat.card_congr (subEqv ψ)
  have : Finite {ψ : (Fin N → ℤ) →+ Group0 B // Surjective ψ} := by
    have : Finite ((Fin N → ℤ) →+ Group0 B) :=
      Finite.of_injective (fun f i ↦ f (Pi.single i 1)) fun f₁ f₂ h ↦ AddMonoidHom.ext fun x ↦ by
        have hx : x = ∑ i : Fin N, x i • Pi.single i (1 : ℤ) := funext fun j ↦ by
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hx, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hi := congr_fun h i
          dsimp only at hi
          rw [map_zsmul, map_zsmul, hi]
    infer_instance
  have : Finite {L : AddSubgroup (Fin N → ℤ) // L.index = p ^ m} :=
    NumberTheory.CohenLenstra.finite_addSubgroup_index_eq N (pow_pos hp.pos m)
  have : ∀ ψ : {ψ : (Fin N → ℤ) →+ Group0 B // Surjective ψ},
      Finite {L : AddSubgroup ψ.1.ker // L.index = p ^ m} := fun ψ ↦
    Finite.of_equiv _ (subEqv ψ).symm
  let := Fintype.ofFinite {ψ : (Fin N → ℤ) →+ Group0 B // Surjective ψ}
  rw [Nat.card_congr eqv, Nat.card_sigma]
  simp_rw [hfib_card, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card]

end CuriousFormulaAndMoments

end Papers.arxiv_2408_06492
