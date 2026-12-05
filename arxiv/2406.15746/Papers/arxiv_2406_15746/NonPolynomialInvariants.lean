module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CliqueGluing
public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2406_15746.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Non-Polynomial Counting Invariants and Separating-Clique Factorizations

Section 7 (`\label{sec:gph-polys-qn}`, lines 1767–1886) of Graham Farr and Kerri Morgan,
*Graph polynomials: some questions on the edge* (`arXiv:2406.15746v1`), under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2406_15746.homCyc`, `Papers.arxiv_2406_15746.surjHomCyc`,
  `Papers.arxiv_2406_15746.IsStronglyPolynomialSeq`,
  `Papers.arxiv_2406_15746.not_isStronglyPolynomialSeq_cycleGraph`.
* `Papers.arxiv_2406_15746.mcCount`, `Papers.arxiv_2406_15746.mcCount_zero`,
  `Papers.arxiv_2406_15746.mcCount_one`,
  `Papers.arxiv_2406_15746.not_exists_polynomial_mcCount`.
* `Papers.arxiv_2406_15746.embCount`, `Papers.arxiv_2406_15746.maxGenus`,
  `Papers.arxiv_2406_15746.embCount_pos_iff_of_connected`,
  `Papers.arxiv_2406_15746.not_exists_polynomial_embCount`.
* `Papers.arxiv_2406_15746.IsSeparatingClique`, `Papers.arxiv_2406_15746.IsCliqueSeparable`,
  `Papers.arxiv_2406_15746.IsSeparatingClique.exists_chromatic_factorization`.
## Source correspondence
`gph-polys-qns-on-edge-v3.1.tex` (Section 7, lines 1767–1886).
## Formalization Notes
None.
-/

public section
open Set Function SimpleGraph Equiv Equiv.Perm
namespace Papers.arxiv_2406_15746
universe u v

/-! ### 1. Cycle Homomorphism Counts and Strongly Polynomial Sequences -/

/-- Number $\mathrm{HomCyc}(G; q)$ of graph homomorphisms from `G` to `SimpleGraph.cycleGraph q`. -/
noncomputable def homCyc {V : Type u} (G : _root_.SimpleGraph V) (q : ℕ) : ℕ :=
  Nat.card (G →g _root_.SimpleGraph.cycleGraph q)

/-- Unfolding characterization of `homCyc`. -/
theorem homCyc_def {V : Type u} (G : _root_.SimpleGraph V) (q : ℕ) :
    homCyc G q = Nat.card (G →g _root_.SimpleGraph.cycleGraph q) := by rfl

/-- Number of surjective graph homomorphisms from `G` onto `SimpleGraph.cycleGraph q`. -/
noncomputable def surjHomCyc {V : Type u} (G : _root_.SimpleGraph V) (q : ℕ) : ℕ :=
  Nat.card {φ : G →g _root_.SimpleGraph.cycleGraph q // Surjective φ}

/-- Unfolding characterization of `surjHomCyc`. -/
theorem surjHomCyc_def {V : Type u} (G : _root_.SimpleGraph V) (q : ℕ) :
    surjHomCyc G q = Nat.card {φ : G →g _root_.SimpleGraph.cycleGraph q // Surjective φ} := by rfl

/-- Surjective cycle homomorphisms are bounded by all cycle homomorphisms. -/
theorem surjHomCyc_le_homCyc {V : Type u} [Finite V] (G : _root_.SimpleGraph V) (q : ℕ) :
    surjHomCyc G q ≤ homCyc G q := by
  rw [surjHomCyc_def, homCyc_def]
  have _ : Finite (G →g _root_.SimpleGraph.cycleGraph q) :=
    Finite.of_injective (fun φ : G →g _root_.SimpleGraph.cycleGraph q ↦ (φ : V → Fin q))
      fun _ _ h ↦ DFunLike.coe_injective h
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Target sequence `H` is *strongly polynomial* if `n ↦ Nat.card (G →g H n)` is polynomial. -/
def IsStronglyPolynomialSeq {W : ℕ → Type u} (H : (n : ℕ) → _root_.SimpleGraph (W n)) : Prop :=
  ∀ (V : Type v) [Fintype V] (G : _root_.SimpleGraph V),
    ∃ P : Polynomial ℂ, ∀ n : ℕ, P.eval (n : ℂ) = (Nat.card (G →g H n) : ℂ)

/-- Unfolding characterization of `IsStronglyPolynomialSeq`. -/
theorem isStronglyPolynomialSeq_def {W : ℕ → Type u} (H : (n : ℕ) → _root_.SimpleGraph (W n)) :
    IsStronglyPolynomialSeq.{u, v} H ↔ ∀ (V : Type v) [Fintype V] (G : _root_.SimpleGraph V),
      ∃ P : Polynomial ℂ, ∀ n : ℕ, P.eval (n : ℂ) = (Nat.card (G →g H n) : ℂ) := by rfl

/-- Simp characterization of `IsStronglyPolynomialSeq`. -/
@[simp, grind =] theorem isStronglyPolynomialSeq_iff {W : ℕ → Type u}
    {H : (n : ℕ) → _root_.SimpleGraph (W n)} :
    IsStronglyPolynomialSeq.{u, v} H ↔ ∀ (V : Type v) [Fintype V] (G : _root_.SimpleGraph V),
      ∃ P : Polynomial ℂ, ∀ n : ℕ, P.eval (n : ℂ) = (Nat.card (G →g H n) : ℂ) := by rfl

/-- Complete graphs `n ↦ completeGraph (Fin n)` form a strongly polynomial sequence. -/
theorem isStronglyPolynomialSeq_completeGraph :
    IsStronglyPolynomialSeq (fun n ↦ completeGraph (Fin n)) := by
  rw [isStronglyPolynomialSeq_def]; intro V _ G
  refine ⟨G.chromaticPolynomial.map (algebraMap ℤ ℂ), fun n ↦ ?_⟩
  have heval : ∀ p : Polynomial ℤ,
      (p.map (algebraMap ℤ ℂ)).eval (n : ℂ) = ((p.eval (n : ℤ) : ℤ) : ℂ) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, ihp, ihq]; push_cast; rfl
    | monomial k a => simp
  rw [heval, G.eval_chromaticPolynomial_natCast_eq_natCard n, Int.cast_natCast]

/-- Every even cycle graph `SimpleGraph.cycleGraph (2 * k)` is $2$-colourable. -/
theorem colorable_two_cycleGraph_even (k : ℕ) :
    (_root_.SimpleGraph.cycleGraph (2 * k)).Colorable 2 := by
  rcases k with _ | k
  · exact ⟨Coloring.mk Fin.elim0 fun {v} ↦ v.elim0⟩
  · refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) fun {u v} hadj heq ↦ ?_⟩
    rw [_root_.SimpleGraph.cycleGraph_adj'] at hadj
    have hmod : u.val % 2 = v.val % 2 := Fin.mk.inj heq
    have hu : u.val < 2 * (k + 1) := u.isLt; have hv : v.val < 2 * (k + 1) := v.isLt
    have hsub : ∀ a b : Fin (2 * (k + 1)),
        (a - b).val = if b.val ≤ a.val then a.val - b.val else 2 * (k + 1) + a.val - b.val := by
      intro a b; by_cases hba : b.val ≤ a.val
      · simp only [hba, ↓reduceIte]; exact Fin.sub_val_of_le hba
      · simp only [hba, ↓reduceIte]
        have := Fin.coe_sub_iff_lt.mpr (Nat.lt_of_not_ge hba); omega
    rcases hadj with h1 | h1 <;> [rw [hsub u v] at h1; rw [hsub v u] at h1] <;>
      (split_ifs at h1 <;> omega)

private theorem not_colorable_two_completeGraph3 : ¬ (completeGraph (Fin 3)).Colorable 2 :=
  fun hcol ↦ by
    have hle := Colorable.card_le_of_pairwise_adj hcol id fun _ _ hne ↦ hne
    rw [Nat.card_fin] at hle; omega

/-- For every `k : ℕ`, `homCyc (completeGraph (Fin 3)) (2 * k) = 0`. -/
theorem homCyc_completeGraph3_even (k : ℕ) : homCyc (completeGraph (Fin 3)) (2 * k) = 0 := by
  rw [homCyc_def]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun φ ↦ ?_⟩)
  obtain ⟨c⟩ := colorable_two_cycleGraph_even k; exact not_colorable_two_completeGraph3 ⟨c.comp φ⟩

/-- For all `k : ℕ` (covering all even `q = 2 * k + 4 ≥ 4`), `homCyc K₃ (2 * k + 4) = 0`. -/
@[simp] theorem homCyc_completeGraph3_two_mul_add_four (k : ℕ) :
    homCyc (completeGraph (Fin 3)) (2 * k + 4) = 0 := by
  simpa [Nat.mul_add] using homCyc_completeGraph3_even (k + 2)

/-- Surjective cycle homomorphisms from $K_3$ to `cycleGraph (2 * k + 4)` vanish for all `k`. -/
@[simp] theorem surjHomCyc_completeGraph3_two_mul_add_four (k : ℕ) :
    surjHomCyc (completeGraph (Fin 3)) (2 * k + 4) = 0 :=
  Nat.eq_zero_of_le_zero ((surjHomCyc_le_homCyc _ _).trans
    (homCyc_completeGraph3_two_mul_add_four k).le)

private noncomputable def homCompleteGraph3Cycle3EquivPerm :
    (completeGraph (Fin 3) →g _root_.SimpleGraph.cycleGraph 3) ≃ Equiv.Perm (Fin 3) where
  toFun φ :=
    have hinj : Injective φ := fun _ _ huv ↦ by_contra fun hne ↦
      (_root_.SimpleGraph.cycleGraph 3).ne_of_adj (φ.map_rel hne) huv
    Equiv.ofBijective φ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  invFun σ := ⟨σ, fun hne ↦ by
    rw [_root_.SimpleGraph.cycleGraph_three_eq_top]; exact σ.injective.ne hne⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- At `q = 3`, `homCyc (completeGraph (Fin 3)) 3 = 6`. -/
@[simp] theorem homCyc_completeGraph3_three : homCyc (completeGraph (Fin 3)) 3 = 6 := by
  rw [homCyc_def, Nat.card_congr homCompleteGraph3Cycle3EquivPerm, Nat.card_perm, Nat.card_fin]
  decide

/-- At `q = 3`, every homomorphism $K_3 \to C_3$ is surjective, giving count `6`. -/
@[simp] theorem surjHomCyc_completeGraph3_three : surjHomCyc (completeGraph (Fin 3)) 3 = 6 := by
  rw [surjHomCyc_def, Nat.card_congr (Equiv.subtypeUnivEquiv
    (p := fun φ : completeGraph (Fin 3) →g _root_.SimpleGraph.cycleGraph 3 ↦ Surjective φ)
    fun φ ↦ (homCompleteGraph3Cycle3EquivPerm φ).surjective),
    ← homCyc_def, homCyc_completeGraph3_three]

private theorem poly_eq_const_of_infinite_nat_shift {P : Polynomial ℂ} {c : ℂ}
    {f : ℕ → ℕ} (hf : Injective f) (heval : ∀ k : ℕ, P.eval (f k : ℂ) = c) :
    P = Polynomial.C c := by
  refine Polynomial.eq_of_infinite_eval_eq P (Polynomial.C c) <|
    (Set.infinite_range_of_injective (Nat.cast_injective.comp hf)).mono ?_
  rintro _ ⟨k, rfl⟩; simp [heval k]

/-- No polynomial `P : Polynomial ℂ` agrees with `homCyc (completeGraph (Fin 3)) q` for `q ≥ 3`. -/
theorem not_exists_polynomial_homCyc_completeGraph3 :
    ¬ ∃ P : Polynomial ℂ,
      ∀ q : ℕ, 3 ≤ q → P.eval (q : ℂ) = (homCyc (completeGraph (Fin 3)) q : ℂ) := by
  rintro ⟨P, hP⟩
  have hzero : P = Polynomial.C 0 :=
    poly_eq_const_of_infinite_nat_shift (f := fun k ↦ 2 * k + 4) (fun a b h ↦ by dsimp at h; omega)
      fun k ↦ by rw [hP (2 * k + 4) (by omega), homCyc_completeGraph3_two_mul_add_four]; simp
  have h3 := hP 3 (le_refl 3)
  rw [hzero, Polynomial.eval_C, homCyc_completeGraph3_three] at h3; norm_num at h3

/-- No polynomial `P : Polynomial ℂ` agrees with `surjHomCyc K₃ q` for `q ≥ 3`. -/
theorem not_exists_polynomial_surjHomCyc_completeGraph3 :
    ¬ ∃ P : Polynomial ℂ,
      ∀ q : ℕ, 3 ≤ q → P.eval (q : ℂ) = (surjHomCyc (completeGraph (Fin 3)) q : ℂ) := by
  rintro ⟨P, hP⟩
  have hzero : P = Polynomial.C 0 :=
    poly_eq_const_of_infinite_nat_shift (f := fun k ↦ 2 * k + 4) (fun a b h ↦ by dsimp at h; omega)
      fun k ↦ by rw [hP (2 * k + 4) (by omega), surjHomCyc_completeGraph3_two_mul_add_four]; simp
  have h3 := hP 3 (le_refl 3)
  rw [hzero, Polynomial.eval_C, surjHomCyc_completeGraph3_three] at h3; norm_num at h3

/-- The sequence `SimpleGraph.cycleGraph` is not a strongly polynomial sequence of graphs. -/
theorem not_isStronglyPolynomialSeq_cycleGraph :
    ¬ IsStronglyPolynomialSeq.{0, v} _root_.SimpleGraph.cycleGraph := by
  rw [isStronglyPolynomialSeq_def]; intro hstrong
  obtain ⟨P, hP⟩ :=
    hstrong (ULift.{v} (Fin 3)) ((completeGraph (Fin 3)).comap ULift.down)
  refine not_exists_polynomial_homCyc_completeGraph3 ⟨P, fun q _ ↦ ?_⟩
  rw [homCyc_def, hP q]
  congr 1
  exact Nat.card_congr
    { toFun := fun φ ↦ ⟨fun x ↦ φ ⟨x⟩, fun h ↦ φ.map_rel h⟩
      invFun := fun ψ ↦ ⟨fun x ↦ ψ x.down, fun h ↦ ψ.map_rel h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-! ### 2. Bounded Monochromatic Component ($2$-Assignment) Counts `mcCount` -/

/-- Number $\mathrm{mc}(G; s)$ of total $2$-assignments of `G` with all chromons of size `≤ s`. -/
noncomputable def mcCount {V : Type u} (G : _root_.SimpleGraph V) (s : ℕ) : ℕ :=
  Nat.card {f : V → Fin 2 //
    ∀ K : SimpleGraph.Chromon G (PartialAssignment.total f), K.verts.ncard ≤ s}

/-- Unfolding characterization of `mcCount`. -/
theorem mcCount_def {V : Type u} (G : _root_.SimpleGraph V) (s : ℕ) :
    mcCount G s = Nat.card {f : V → Fin 2 //
      ∀ K : SimpleGraph.Chromon G (PartialAssignment.total f), K.verts.ncard ≤ s} := by rfl

/-- Equivalence formulation of `mcCount` in terms of total `PartialColorAssignment V 2`. -/
theorem mcCount_eq_card_total_partialColorAssignment {V : Type u}
    (G : _root_.SimpleGraph V) (s : ℕ) :
    mcCount G s = Nat.card {g : PartialColorAssignment V 2 //
      g.IsTotal ∧ ∀ K : SimpleGraph.Chromon G g, K.verts.ncard ≤ s} := by
  rw [mcCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨PartialAssignment.total f, PartialAssignment.isTotal_total f, hf⟩
      invFun := fun ⟨g, htot, hg⟩ ↦ ⟨PartialAssignment.totalEquiv ⟨g, htot⟩, by
        have heq : PartialAssignment.total (PartialAssignment.totalEquiv ⟨g, htot⟩) = g :=
          congrArg Subtype.val (PartialAssignment.totalEquiv.symm_apply_apply ⟨g, htot⟩)
        exact heq.symm ▸ hg⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨g, htot, _⟩ ↦ Subtype.ext <| by
        change PartialAssignment.total (PartialAssignment.totalEquiv ⟨g, htot⟩) = g
        exact congrArg Subtype.val (PartialAssignment.totalEquiv.symm_apply_apply ⟨g, htot⟩) }

/-- Evaluation of `mcCount` at `s = 0`: `1` if `Fintype.card V = 0`, and `0` otherwise. -/
theorem mcCount_zero {V : Type u} [Fintype V] (G : _root_.SimpleGraph V) :
    mcCount G 0 = if Fintype.card V = 0 then 1 else 0 := by
  rw [mcCount_def]; split_ifs with hcard
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ K ↦
      let ⟨v, _⟩ := K.verts_nonempty; (hemp.false v).elim)]; exact Nat.card_unique
  · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨f, hf⟩ ↦ ?_⟩)
    have hv : v₀ ∈ (⋃ K : SimpleGraph.Chromon G (PartialAssignment.total f), K.verts) := by
      rw [SimpleGraph.Chromon.iUnion_verts_eq_dom]; exact mem_univ v₀
    obtain ⟨K, hvK⟩ := mem_iUnion.mp hv
    have hpos : 0 < K.verts.ncard := (Set.ncard_pos (Set.toFinite K.verts)).mpr ⟨v₀, hvK⟩
    have := hf K; omega

private theorem chromon_ncard_le_one_iff_coloring {V : Type u} [Finite V]
    (G : _root_.SimpleGraph V) (f : V → Fin 2) :
    (∀ K : SimpleGraph.Chromon G (PartialAssignment.total f), K.verts.ncard ≤ 1) ↔
      ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v := by
  constructor
  · intro hf u v hadj heq
    have hu : u ∈ (PartialAssignment.total f).colorClass (f u) := by simp
    have hv : v ∈ (PartialAssignment.total f).colorClass (f u) := by simp [heq]
    let K : SimpleGraph.Chromon G (PartialAssignment.total f) :=
      ⟨f u, (G.induce ((PartialAssignment.total f).colorClass (f u))).connectedComponentMk ⟨u, hu⟩⟩
    have huK : u ∈ K.verts :=
      (SimpleGraph.Chromon.mem_verts_iff K).mpr ⟨hu, ConnectedComponent.connectedComponentMk_mem⟩
    have hvK : v ∈ K.verts := (SimpleGraph.Chromon.mem_verts_iff K).mpr ⟨hv,
      ConnectedComponent.eq.mpr
        (Adj.reachable (show (G.induce _).Adj ⟨v, hv⟩ ⟨u, hu⟩ from hadj.symm))⟩
    have hpair : ({u, v} : Set V) ⊆ K.verts := by rintro x (rfl | rfl) <;> assumption
    have hcard_pair : ({u, v} : Set V).ncard = 2 := Set.ncard_pair hadj.ne
    have hle_card := Set.ncard_le_ncard hpair (Set.toFinite K.verts); have := hf K; omega
  · intro hvalid ⟨c, comp⟩
    refine Set.ncard_le_one_iff_subsingleton.mpr fun x hx y hy ↦ ?_
    obtain ⟨hxC, hxsupp⟩ := (SimpleGraph.Chromon.mem_verts_iff ⟨c, comp⟩).mp hx
    obtain ⟨_, hysupp⟩ := (SimpleGraph.Chromon.mem_verts_iff ⟨c, comp⟩).mp hy
    obtain ⟨p⟩ := ConnectedComponent.eq.mp (hxsupp.trans hysupp.symm)
    cases p with
    | nil => rfl
    | @cons _ b _ hadj _ =>
      exact (hvalid hadj ((by simpa using hxC : f x = c).trans
        (by simpa using b.2 : f b.1 = c).symm)).elim

private theorem zmod2_sub_eq_of_ne {a b a₀ b₀ : ZMod 2} (hab : a ≠ b) (h0 : a₀ ≠ b₀) :
    a - a₀ = b - b₀ := by
  fin_cases a <;> fin_cases b <;> fin_cases a₀ <;> fin_cases b₀ <;>
    first | exact absurd rfl hab | exact absurd rfl h0 | decide

private noncomputable def coloringZMod2Equiv {V : Type u} (G : _root_.SimpleGraph V)
    (c₀ : G.Coloring (ZMod 2)) :
    G.Coloring (ZMod 2) ≃ (G.ConnectedComponent → ZMod 2) where
  toFun c :=
    have hwalk : ∀ {u v : V} (_ : G.Walk u v), c u - c₀ u = c v - c₀ v := fun p ↦ by
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (zmod2_sub_eq_of_ne (c.valid hadj) (c₀.valid hadj)).trans ih
    ConnectedComponent.lift (fun v ↦ c v - c₀ v) fun _ _ p _ ↦ hwalk p
  invFun δ := Coloring.mk (fun v ↦ c₀ v + δ (G.connectedComponentMk v)) fun {_ _} hadj hEq ↦ by
    rw [ConnectedComponent.eq.mpr hadj.reachable] at hEq
    exact c₀.valid hadj (add_right_cancel hEq)
  left_inv c := by ext v; change c₀ v + (c v - c₀ v) = c v; ring
  right_inv δ := by
    funext K; induction K using ConnectedComponent.ind with | h v =>
    change (c₀ v + δ (G.connectedComponentMk v)) - c₀ v = δ (G.connectedComponentMk v); ring

/-- Evaluation of `mcCount` at `s = 1`: `2 ^ Nat.card G.ConnectedComponent` if `G.Colorable 2` and
`0` otherwise. -/
theorem mcCount_one {V : Type u} [Finite V] (G : _root_.SimpleGraph V) :
    mcCount G 1 =
      @ite ℕ (G.Colorable 2) (Classical.propDecidable _) (2 ^ Nat.card G.ConnectedComponent) 0 := by
  classical
  rw [mcCount_def]
  let eCol : {f : V → Fin 2 //
      ∀ K : SimpleGraph.Chromon G (PartialAssignment.total f), K.verts.ncard ≤ 1} ≃
      G.Coloring (Fin 2) :=
    { toFun := fun ⟨f, hf⟩ ↦ Coloring.mk f fun hadj ↦
        (chromon_ncard_le_one_iff_coloring G f).mp hf hadj
      invFun := fun c ↦ ⟨c, (chromon_ncard_le_one_iff_coloring G c).mpr fun _ _ h ↦ c.valid h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Nat.card_congr eCol]
  by_cases hcol : G.Colorable 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hcol).elim]
    obtain ⟨cFin⟩ := hcol
    let eZ : Fin 2 ≃ ZMod 2 := finCongr rfl
    have _ : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk fun K ↦ K.ind fun v ↦ ⟨v, rfl⟩
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    rw [Nat.card_congr ((G.recolorOfEquiv eZ).trans
      (coloringZMod2Equiv G (G.recolorOfEquiv eZ cFin))),
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Nat.card_eq_fintype_card]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hcol h).elim]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun c ↦ hcol ⟨c⟩⟩)

/-- For all `s ≥ Fintype.card V`, `mcCount G s = 2 ^ Fintype.card V`. -/
theorem mcCount_of_card_le {V : Type u} [Fintype V] (G : _root_.SimpleGraph V) {s : ℕ}
    (hs : Fintype.card V ≤ s) : mcCount G s = 2 ^ Fintype.card V := by
  classical
  rw [mcCount_def]
  have hall : ∀ f : V → Fin 2,
      ∀ K : SimpleGraph.Chromon G (PartialAssignment.total f), K.verts.ncard ≤ s := fun _ K ↦
    (Set.ncard_le_ncard (subset_univ _) (Set.toFinite _)).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; exact hs)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

/-- On any nonempty finite vertex set `V`, `mcCount G s` is not given by a polynomial in `s`. -/
theorem not_exists_polynomial_mcCount {V : Type u} [Finite V] [Nonempty V]
    (G : _root_.SimpleGraph V) :
    ¬ ∃ P : Polynomial ℂ, ∀ s : ℕ, P.eval (s : ℂ) = (mcCount G s : ℂ) := by
  let _ : Fintype V := Fintype.ofFinite V
  rintro ⟨P, hP⟩
  let n : ℕ := Fintype.card V
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hconst : P = Polynomial.C ((2 : ℂ) ^ n) :=
    poly_eq_const_of_infinite_nat_shift (f := fun k ↦ k + n) (fun a b h ↦ by dsimp at h; omega)
      fun k ↦ by rw [hP (k + n), mcCount_of_card_le G (by omega : n ≤ k + n)]; simp [n]
  have h0 := hP 0
  rw [hconst, Polynomial.eval_C, mcCount_zero, ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
    Nat.cast_zero] at h0
  exact pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0) h0

/-! ### 3. Orientable $2$-Cell Combinatorial Embeddings by Genus `embCount` -/

/-- Number $\mathrm{emb}(G; g)$ of orientable $2$-cell dart rotation schemes of `G` of genus `g`. -/
noncomputable def embCount {V : Type u} [Finite V] (G : _root_.SimpleGraph V) (g : ℕ) : ℕ :=
  Nat.card {ρ : Perm G.Dart // G.IsGraphRotation ρ ∧ G.rotationGenus ρ = g}

/-- Unfolding characterization of `embCount`. -/
theorem embCount_def {V : Type u} [Finite V] (G : _root_.SimpleGraph V) (g : ℕ) :
    embCount G g =
      Nat.card {ρ : Perm G.Dart // G.IsGraphRotation ρ ∧ G.rotationGenus ρ = g} := by rfl

/-- Maximum orientable genus of `G` across all dart rotation schemes `G.IsGraphRotation ρ`. -/
noncomputable def maxGenus {V : Type u} [Finite V] (G : _root_.SimpleGraph V) : ℕ :=
  sSup {g : ℕ | ∃ ρ : Perm G.Dart, G.IsGraphRotation ρ ∧ G.rotationGenus ρ = g}

/-- Unfolding characterization of `maxGenus`. -/
theorem maxGenus_def {V : Type u} [Finite V] (G : _root_.SimpleGraph V) :
    maxGenus G =
      sSup {g : ℕ | ∃ ρ : Perm G.Dart, G.IsGraphRotation ρ ∧ G.rotationGenus ρ = g} := by rfl

private theorem bddAbove_rotationGenus_set {V : Type u} [Finite V] (G : _root_.SimpleGraph V) :
    BddAbove {g : ℕ | ∃ ρ : Perm G.Dart, G.IsGraphRotation ρ ∧ G.rotationGenus ρ = g} := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  refine ((Set.toFinite (Set.range G.rotationGenus)).subset ?_).bddAbove
  rintro g ⟨ρ, _, h⟩; exact ⟨ρ, h⟩

/-- Every rotation system `ρ` on `G` has genus at most `maxGenus G`. -/
theorem rotationGenus_le_maxGenus {V : Type u} [Finite V] {G : _root_.SimpleGraph V}
    {ρ : Perm G.Dart} (hρ : G.IsGraphRotation ρ) : G.rotationGenus ρ ≤ maxGenus G := by
  rw [maxGenus_def]; exact le_csSup (bddAbove_rotationGenus_set G) ⟨ρ, hρ, rfl⟩

/-- Every finite simple graph admits a rotation system realizing `maxGenus G`. -/
theorem exists_isGraphRotation_rotationGenus_eq_maxGenus {V : Type u} [Finite V]
    (G : _root_.SimpleGraph V) :
    ∃ ρ : Perm G.Dart, G.IsGraphRotation ρ ∧ G.rotationGenus ρ = maxGenus G := by
  rw [maxGenus_def]
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨ρ₀, hρ₀⟩ := G.exists_isGraphRotation
  have hne : {g : ℕ | ∃ ρ : Perm G.Dart, G.IsGraphRotation ρ ∧ G.rotationGenus ρ = g}.Nonempty :=
    ⟨G.rotationGenus ρ₀, ⟨ρ₀, hρ₀, rfl⟩⟩
  exact Nat.sSup_mem hne (bddAbove_rotationGenus_set G)

/-- The minimum genus `G.graphGenus` never exceeds `maxGenus G`. -/
theorem graphGenus_le_maxGenus {V : Type u} [Finite V] (G : _root_.SimpleGraph V) :
    G.graphGenus ≤ maxGenus G := by
  obtain ⟨ρ, hρ, hEq⟩ := G.exists_isGraphRotation_rotationGenus_eq_graphGenus
  exact hEq ▸ rotationGenus_le_maxGenus hρ

/-- Above `maxGenus G`, `embCount G g = 0`. -/
theorem embCount_eq_zero_of_maxGenus_lt {V : Type u} [Finite V] (G : _root_.SimpleGraph V) {g : ℕ}
    (hg : maxGenus G < g) : embCount G g = 0 := by
  rw [embCount_def]
  exact Nat.card_eq_zero.mpr
    (Or.inl ⟨fun ⟨_, hρ, hEq⟩ ↦ Nat.not_lt.mpr (hEq ▸ rotationGenus_le_maxGenus hρ) hg⟩)

/-- Euler–Betti upper bound `2 * maxGenus G ≤ |E| - |V| + 1` for finite connected `G`. -/
theorem two_mul_maxGenus_le_betti {V : Type u} [Fintype V] {G : _root_.SimpleGraph V}
    (hconn : G.Connected) :
    2 * (maxGenus G : ℤ) ≤ (G.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) + 1 := by
  classical
  obtain ⟨ρ, hρ, hEq⟩ := exists_isGraphRotation_rotationGenus_eq_maxGenus G; rw [← hEq]
  by_cases hd : Nonempty G.Dart
  · have heuler := euler_formula_of_isGraphRotation hconn hd hρ
    have hE : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    obtain ⟨d₀⟩ := hd
    have hF : 1 ≤ Fintype.card (RotationFace G ρ) :=
      Fintype.card_pos_iff.mpr ⟨rotationFaceOf G ρ d₀⟩
    omega
  · have hempD : IsEmpty G.Dart := not_nonempty_iff.mp hd
    have hsub : Subsingleton V := ⟨fun u v ↦ by
      obtain ⟨p⟩ := hconn.preconnected u v
      cases p with
      | nil => rfl
      | @cons _ b _ hab _ => exact (hempD.false ⟨(u, b), hab⟩).elim⟩
    have _ : Unique V := uniqueOfSubsingleton hconn.nonempty.some
    have hV : Fintype.card V = 1 := Fintype.card_unique
    have hE : G.edgeSet = ∅ := by
      ext e; simp only [mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with | _ a b => exact fun hab ↦ hempD.false ⟨(a, b), hab⟩
    have htwo := two_mul_rotationGenus G ρ
    have horb : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun q ↦ Quotient.inductionOn q hempD.false⟩)
    have hchar : TauCeti.dartEulerChar ρ (dartSymmPerm G) = 0 := by
      rw [TauCeti.dartEulerChar_def]
      have h0 : ∀ σ : Perm G.Dart, TauCeti.orbitCount σ = 0 := fun σ ↦ by
        rw [TauCeti.orbitCount_def]
        exact Nat.card_eq_zero.mpr (Or.inl ⟨fun q ↦ Quotient.inductionOn q hempD.false⟩)
      have hinv : TauCeti.involutionEdgeCount (dartSymmPerm G) = 0 := by
        have := TauCeti.two_mul_involutionEdgeCount_of_isPerfectMatching
          (isPerfectMatching_dartSymmPerm G)
        have : Fintype.card G.Dart = 0 := Fintype.card_eq_zero; omega
      rw [h0, h0, hinv]; rfl
    rw [horb, hchar] at htwo; rw [hE, Set.ncard_empty, hV]; omega

/-- For finite connected `G`, `embCount G g = 0` whenever `2 * g > |E| - |V| + 1`. -/
theorem embCount_eq_zero_of_betti_lt {V : Type u} [Fintype V] {G : _root_.SimpleGraph V}
    (hconn : G.Connected) {g : ℕ}
    (hg : (G.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) + 1 < 2 * (g : ℤ)) :
    embCount G g = 0 := by
  have hmax := two_mul_maxGenus_le_betti hconn; exact embCount_eq_zero_of_maxGenus_lt G (by omega)

private theorem isGraphRotation_conj_of_fst_eq {V : Type u} {G : _root_.SimpleGraph V}
    {ρ σ : Perm G.Dart} (hρ : G.IsGraphRotation ρ) (hσ : ∀ d : G.Dart, (σ d).fst = d.fst) :
    G.IsGraphRotation (σ * ρ * σ⁻¹) := by
  have hσinv : ∀ d : G.Dart, (σ⁻¹ d).fst = d.fst := fun d ↦ by simpa using (hσ (σ⁻¹ d)).symm
  rw [isGraphRotation_iff]; intro d₁ d₂
  rw [Equiv.Perm.sameCycle_conj, (isGraphRotation_iff G ρ).mp hρ, hσinv, hσinv]

private theorem rotationGenus_conj_swap_step {V : Type u} [Finite V]
    {G : _root_.SimpleGraph V} [DecidableEq G.Dart] (hconn : G.Connected) (hd : Nonempty G.Dart)
    {ρ : Perm G.Dart} (hρ : G.IsGraphRotation ρ) {a b : G.Dart} (hab : a.fst = b.fst) :
    G.IsGraphRotation (Equiv.swap a b * ρ * Equiv.swap a b) ∧
      G.rotationGenus (Equiv.swap a b * ρ * Equiv.swap a b) ≤ G.rotationGenus ρ + 1 ∧
      G.rotationGenus ρ ≤ G.rotationGenus (Equiv.swap a b * ρ * Equiv.swap a b) + 1 := by
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : Fintype V := Fintype.ofFinite V; set τ : Perm G.Dart := Equiv.swap a b
  have hτfst : ∀ d : G.Dart, (τ d).fst = d.fst := fun d ↦ by
    by_cases hda : d = a
    · subst hda; simp [τ, hab]
    · by_cases hdb : d = b
      · subst hdb; simp [τ, hab]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hda hdb]
  have hρ' : G.IsGraphRotation (τ * ρ * τ) := by
    have hinv : τ⁻¹ = τ := Equiv.swap_inv a b; rw [← hinv]
    exact isGraphRotation_conj_of_fst_eq hρ hτfst
  let α := dartSymmPerm G
  have hstep1 : ∀ π : Perm G.Dart,
      TauCeti.orbitCount (π * τ) ≤ TauCeti.orbitCount π + 1 ∧
        TauCeti.orbitCount π ≤ TauCeti.orbitCount (π * τ) + 1 := fun π ↦ by
    by_cases hne : a = b
    · subst hne; rw [show τ = 1 from Equiv.swap_self a, mul_one]; omega
    · have hswap : ∀ g ∈ ([τ] : List (Perm G.Dart)), g.IsSwap := fun g hg ↦ by
        rw [List.mem_singleton] at hg; exact hg ▸ ⟨a, b, hne, rfl⟩
      have hle1 := π.orbitCount_mul_prod_le_orbitCount_add_length hswap
      have hle2 := (π * τ).orbitCount_mul_prod_le_orbitCount_add_length hswap
      simp only [List.prod_singleton, List.length_singleton, mul_assoc, τ,
        Equiv.swap_mul_self, mul_one] at hle1 hle2
      exact ⟨hle1, hle2⟩
  have hA := hstep1 (α * τ * ρ); have hB := hstep1 (ρ * α)
  have hcomm1 : TauCeti.orbitCount (α * τ * ρ) = TauCeti.orbitCount (ρ * α * τ) := by
    rw [show α * τ * ρ = (α * τ) * ρ from rfl, TauCeti.orbitCount_mul_comm, mul_assoc]
  have hcomm2 : TauCeti.orbitCount (ρ * α) = TauCeti.orbitCount (α * ρ) :=
    TauCeti.orbitCount_mul_comm ρ α
  have hF1 : Nat.card (RotationFace G ρ) = TauCeti.orbitCount (α * ρ) := by
    rw [← orbitCount_rotationFacePerm G ρ, TauCeti.orbitCount_def]; rfl
  have hF2 : Nat.card (RotationFace G (τ * ρ * τ)) = TauCeti.orbitCount (α * τ * ρ * τ) := by
    rw [show α * τ * ρ * τ = α * (τ * ρ * τ) by simp [mul_assoc],
      ← orbitCount_rotationFacePerm G (τ * ρ * τ), TauCeti.orbitCount_def]; rfl
  have he1 := euler_formula_of_isGraphRotation hconn hd hρ
  have he2 := euler_formula_of_isGraphRotation hconn hd hρ'
  simp_rw [Fintype.card_eq_nat_card] at he1 he2
  rw [hF1] at he1; rw [hF2] at he2
  refine ⟨hρ', ?_, ?_⟩ <;> omega

private theorem exists_fst_preserving_conj {V : Type u} [Finite V]
    {G : _root_.SimpleGraph V} {ρ₀ ρ₁ : Perm G.Dart}
    (hρ₀ : G.IsGraphRotation ρ₀) (hρ₁ : G.IsGraphRotation ρ₁) :
    ∃ σ : Perm G.Dart, (∀ d : G.Dart, (σ d).fst = d.fst) ∧ σ * ρ₀ * σ⁻¹ = ρ₁ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let fiberEquiv : ∀ v : V, {d : G.Dart // d.fst = v} ≃ {d : G.Dart // d.fst = v} := fun v ↦
    if h : ∃ d₀ : G.Dart, d₀.fst = v then
      (vertexCycleEquiv hρ₀ h.choose h.choose_spec).symm.trans
        (vertexCycleEquiv hρ₁ h.choose h.choose_spec)
    else Equiv.refl _
  let eSigma : G.Dart ≃ Σ v : V, {d : G.Dart // d.fst = v} :=
    (Equiv.sigmaFiberEquiv fun d : G.Dart ↦ d.fst).symm
  let σ : Perm G.Dart := eSigma.trans ((Equiv.sigmaCongrRight fiberEquiv).trans eSigma.symm)
  have hfib : ∀ (x : G.Dart) (w : V) (hxw : x.fst = w), σ x = (fiberEquiv w ⟨x, hxw⟩).1 := by
    rintro x _ rfl; rfl
  refine ⟨σ, fun d ↦ (fiberEquiv d.fst ⟨d, rfl⟩).2, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]; ext d : 1; simp only [Perm.mul_apply]
  let v := d.fst; have hv : ∃ d₀ : G.Dart, d₀.fst = v := ⟨d, rfl⟩
  let d₀ := hv.choose; have hd₀ : d₀.fst = v := hv.choose_spec
  have hdeg_pos : 0 < G.degree v :=
    Finset.card_pos.mpr ⟨d₀.snd, (G.mem_neighborFinset v d₀.snd).mpr (hd₀ ▸ d₀.adj)⟩
  let _ : NeZero (G.degree v) := ⟨Nat.ne_of_gt hdeg_pos⟩
  let e₀ := vertexCycleEquiv hρ₀ d₀ hd₀; let e₁ := vertexCycleEquiv hρ₁ d₀ hd₀
  let i : Fin (G.degree v) := e₀.symm ⟨d, rfl⟩
  have hdi : (e₀ i).1 = d := congrArg Subtype.val (e₀.apply_symm_apply ⟨d, rfl⟩)
  have hσd : σ d = (e₁ i).1 := by rw [hfib d v rfl]; simp [fiberEquiv, hv, e₀, e₁, i, d₀]
  have hρ₀d : ρ₀ d = (e₀ (i + 1)).1 := by rw [← hdi, ← vertexCycleEquiv_add_one hρ₀ d₀ hd₀ i]
  have hσρ₀ : σ (ρ₀ d) = (e₁ (i + 1)).1 := by
    have hv' : (ρ₀ d).fst = v := hρ₀.fst_apply d
    rw [hfib (ρ₀ d) v hv']
    have heq : (⟨ρ₀ d, hv'⟩ : {x : G.Dart // x.fst = v}) = e₀ (i + 1) := Subtype.ext hρ₀d
    simp [fiberEquiv, hv, heq, e₀, e₁, d₀]
  rw [hσρ₀, hσd, vertexCycleEquiv_add_one hρ₁ d₀ hd₀ i]

/-- **Duke's Genus Interpolation Theorem** for finite connected simple graphs: `0 < embCount G g`
holds if and only if `G.graphGenus ≤ g ∧ g ≤ maxGenus G`. -/
theorem embCount_pos_iff_of_connected {V : Type u} [Finite V] {G : _root_.SimpleGraph V}
    (hconn : G.Connected) {g : ℕ} :
    0 < embCount G g ↔ G.graphGenus ≤ g ∧ g ≤ maxGenus G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  constructor
  · intro hpos; rw [embCount_def] at hpos
    obtain ⟨⟨⟨ρ, hρ, rfl⟩⟩, _⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨graphGenus_le_rotationGenus hρ, rotationGenus_le_maxGenus hρ⟩
  · rintro ⟨hmin, hmax⟩; rw [embCount_def]; refine Nat.card_pos_iff.mpr ⟨?_, inferInstance⟩
    by_cases hd : Nonempty G.Dart
    · obtain ⟨ρ₀, hρ₀, hg₀⟩ := G.exists_isGraphRotation_rotationGenus_eq_graphGenus
      obtain ⟨ρ₁, hρ₁, hg₁⟩ := exists_isGraphRotation_rotationGenus_eq_maxGenus G
      obtain ⟨σ, hσfst, hconj⟩ := exists_fst_preserving_conj hρ₀ hρ₁
      have hchain : ∀ s : Finset V, ∀ τ : Perm G.Dart,
          (∀ d : G.Dart, (τ d).fst = d.fst) → (∀ d : G.Dart, d.fst ∉ s → τ d = d) →
          ∀ ρ : Perm G.Dart, G.IsGraphRotation ρ →
          ∀ k : ℕ, (G.rotationGenus ρ ≤ k ∧ k ≤ G.rotationGenus (τ * ρ * τ⁻¹)) ∨
                   (G.rotationGenus (τ * ρ * τ⁻¹) ≤ k ∧ k ≤ G.rotationGenus ρ) →
          ∃ ρ' : Perm G.Dart, G.IsGraphRotation ρ' ∧ G.rotationGenus ρ' = k := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          intro τ _ hsupp ρ hρ k hk
          have hτ1 : τ = 1 := by ext d : 1; exact hsupp d (Finset.notMem_empty _)
          rw [hτ1, one_mul, inv_one, mul_one] at hk; exact ⟨ρ, hρ, by omega⟩
        | @insert v s _ ih =>
          intro τ hτfst hsupp ρ hρ k hk
          let πv : Perm {d : G.Dart // d.fst = v} :=
            { toFun := fun d ↦ ⟨τ d.1, (hτfst d.1).trans d.2⟩
              invFun := fun d ↦ ⟨τ⁻¹ d.1, by
                have h := hτfst (τ⁻¹ d.1)
                have hmul : τ (τ⁻¹ d.1) = d.1 := by change (τ * τ⁻¹) d.1 = d.1; simp
                rw [hmul] at h; exact h.symm.trans d.2⟩
              left_inv := fun d ↦ Subtype.ext (by simp)
              right_inv := fun d ↦ Subtype.ext (by simp) }
          let τs : Perm G.Dart := Perm.ofSubtype πv⁻¹ * τ
          have hτsfst : ∀ d : G.Dart, (τs d).fst = d.fst := fun d ↦ by
            simp only [τs, Perm.mul_apply]
            by_cases hdv : (τ d).fst = v
            · rw [Perm.ofSubtype_apply_of_mem πv⁻¹ hdv]
              exact (πv⁻¹ ⟨τ d, hdv⟩).2.trans ((hτfst d).symm.trans hdv).symm
            · rw [Perm.ofSubtype_apply_of_not_mem πv⁻¹ hdv, hτfst]
          have hτssupp : ∀ d : G.Dart, d.fst ∉ s → τs d = d := fun d hd_not_s ↦ by
            simp only [τs, Perm.mul_apply]
            by_cases hdv : d.fst = v
            · have htdv : (τ d).fst = v := (hτfst d).trans hdv
              rw [Perm.ofSubtype_apply_of_mem πv⁻¹ htdv]
              change (πv.symm ⟨τ d, htdv⟩).1 = d; simp [πv]
            · rw [hsupp d (by simp [hdv, hd_not_s]), Perm.ofSubtype_apply_of_not_mem πv⁻¹ hdv]
          let ρs := τs * ρ * τs⁻¹
          have hρs : G.IsGraphRotation ρs := isGraphRotation_conj_of_fst_eq hρ hτsfst
          have hconj_eq : τ * ρ * τ⁻¹ = Perm.ofSubtype πv * ρs * (Perm.ofSubtype πv)⁻¹ := by
            rw [show τ = Perm.ofSubtype πv * τs by simp [τs, ← mul_assoc], mul_inv_rev]
            simp [ρs, mul_assoc]
          have hfiber : ∀ π : Perm {d : G.Dart // d.fst = v}, ∀ m : ℕ,
              (G.rotationGenus ρs ≤ m ∧
                m ≤ G.rotationGenus (Perm.ofSubtype π * ρs * (Perm.ofSubtype π)⁻¹)) ∨
              (G.rotationGenus (Perm.ofSubtype π * ρs * (Perm.ofSubtype π)⁻¹) ≤ m ∧
                m ≤ G.rotationGenus ρs) →
              ∃ ρ' : Perm G.Dart, G.IsGraphRotation ρ' ∧ G.rotationGenus ρ' = m := fun π ↦
            Perm.swap_induction_on π
              (fun m hm ↦ by
                simp only [map_one, one_mul, inv_one, mul_one] at hm; exact ⟨ρs, hρs, by omega⟩)
              fun π₀ x y _ ihπ m hm ↦ by
                set ρ_mid := Perm.ofSubtype π₀ * ρs * (Perm.ofSubtype π₀)⁻¹
                have hρ_mid : G.IsGraphRotation ρ_mid := isGraphRotation_conj_of_fst_eq hρs fun d ↦
                  if hdv : d.fst = v then by
                    rw [Perm.ofSubtype_apply_of_mem π₀ hdv]; exact (π₀ ⟨d, hdv⟩).2.trans hdv.symm
                  else congrArg (fun z : G.Dart ↦ z.fst) (Perm.ofSubtype_apply_of_not_mem π₀ hdv)
                have hstep := rotationGenus_conj_swap_step hconn hd hρ_mid (x.2.trans y.2.symm)
                have htop : Perm.ofSubtype (Equiv.swap x y * π₀) * ρs *
                    (Perm.ofSubtype (Equiv.swap x y * π₀))⁻¹ =
                    Equiv.swap x.1 y.1 * ρ_mid * Equiv.swap x.1 y.1 := by
                  rw [map_mul, mul_inv_rev, Perm.ofSubtype_swap_eq x y, Equiv.swap_inv]
                  simp [ρ_mid, mul_assoc]
                rw [htop] at hm
                by_cases hm_end :
                    m = G.rotationGenus (Equiv.swap x.1 y.1 * ρ_mid * Equiv.swap x.1 y.1)
                · exact ⟨_, hstep.1, hm_end.symm⟩
                · refine ihπ m ?_; have := hstep.2.1; have := hstep.2.2; omega
          rw [hconj_eq] at hk
          by_cases hk_mid : (G.rotationGenus ρ ≤ k ∧ k ≤ G.rotationGenus ρs) ∨
              (G.rotationGenus ρs ≤ k ∧ k ≤ G.rotationGenus ρ)
          · exact ih τs hτsfst hτssupp ρ hρ k hk_mid
          · exact hfiber πv k (by omega)
      obtain ⟨ρ', hρ', hEq⟩ := hchain Finset.univ σ hσfst (fun _ h ↦ (h (Finset.mem_univ _)).elim)
        ρ₀ hρ₀ g (Or.inl ⟨hg₀ ▸ hmin, by rw [hconj, hg₁]; exact hmax⟩)
      exact ⟨⟨ρ', hρ', hEq⟩⟩
    · obtain ⟨ρ₀, hρ₀, hg₀⟩ := G.exists_isGraphRotation_rotationGenus_eq_graphGenus
      obtain ⟨ρ₁, _, hg₁⟩ := exists_isGraphRotation_rotationGenus_eq_maxGenus G
      have _ : IsEmpty G.Dart := not_nonempty_iff.mp hd
      have h01 : G.rotationGenus ρ₀ = G.rotationGenus ρ₁ :=
        congrArg G.rotationGenus (Subsingleton.elim ρ₀ ρ₁)
      exact ⟨⟨ρ₀, hρ₀, by omega⟩⟩

/-- Summing `embCount G g` across `0 ≤ g ≤ maxGenus G` counts all dart rotation schemes of `G`. -/
theorem sum_embCount_eq_card_rotations {V : Type u} [Finite V] (G : _root_.SimpleGraph V) :
    ∑ g ∈ Finset.range (maxGenus G + 1), embCount G g =
      Nat.card {ρ : Perm G.Dart // G.IsGraphRotation ρ} := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let R := {ρ : Perm G.Dart // G.IsGraphRotation ρ}; let _ : Fintype R := Fintype.ofFinite R
  have hcard : ∀ g : ℕ, embCount G g =
      (Finset.univ.filter (fun r : R ↦ G.rotationGenus r.1 = g)).card := fun g ↦ by
    rw [embCount_def, ← Fintype.card_coe]; refine (Nat.card_congr ?_).trans Nat.card_eq_fintype_card
    exact { toFun := fun ⟨ρ, hρ, hg⟩ ↦ ⟨⟨ρ, hρ⟩, by simp [hg]⟩
            invFun := fun ⟨⟨ρ, hρ⟩, hg⟩ ↦ ⟨ρ, hρ, by simpa using hg⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  simp_rw [hcard]; rw [← Finset.card_biUnion]
  · have huniv : (Finset.range (maxGenus G + 1)).biUnion
        (fun g ↦ Finset.univ.filter (fun r : R ↦ G.rotationGenus r.1 = g)) = Finset.univ := by
      ext r; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨G.rotationGenus r.1, Nat.lt_succ_of_le (rotationGenus_le_maxGenus r.2), rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_eq_nat_card]
  · intro g₁ _ g₂ _ hne; refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂; exact hr₁.symm.trans hr₂

/-- Every finite simple graph has a strictly positive total number of rotation schemes. -/
theorem sum_embCount_pos {V : Type u} [Finite V] (G : _root_.SimpleGraph V) :
    0 < ∑ g ∈ Finset.range (maxGenus G + 1), embCount G g := by
  rw [sum_embCount_eq_card_rotations]
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨ρ, hρ⟩ := G.exists_isGraphRotation
  have _ : Nonempty {ρ : Perm G.Dart // G.IsGraphRotation ρ} := ⟨⟨ρ, hρ⟩⟩; exact Nat.card_pos

/-- For every finite simple graph `G`, `embCount G g` is not a polynomial in `g`. -/
theorem not_exists_polynomial_embCount {V : Type u} [Finite V] (G : _root_.SimpleGraph V) :
    ¬ ∃ P : Polynomial ℂ, ∀ g : ℕ, P.eval (g : ℂ) = (embCount G g : ℂ) := by
  rintro ⟨P, hP⟩
  have hzero : P = Polynomial.C 0 :=
    poly_eq_const_of_infinite_nat_shift (f := fun k ↦ maxGenus G + 1 + k)
      (fun a b h ↦ by dsimp at h; omega) fun k ↦ by
        rw [hP, embCount_eq_zero_of_maxGenus_lt G (by omega), Nat.cast_zero]
  obtain ⟨ρ₀, hρ₀⟩ := G.exists_isGraphRotation; let g₀ := G.rotationGenus ρ₀
  have hpos : 0 < embCount G g₀ := by
    rw [embCount_def]
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    have _ : Nonempty {ρ : Perm G.Dart // G.IsGraphRotation ρ ∧ G.rotationGenus ρ = g₀} :=
      ⟨⟨ρ₀, hρ₀, rfl⟩⟩; exact Nat.card_pos
  have hev := hP g₀; rw [hzero, Polynomial.eval_C] at hev
  have := Nat.cast_eq_zero.mp hev.symm; omega

/-! ### 4. Separating Cliques and Whitney's Chromatic Factorization -/

/-- `S` is a *separating clique* of `G` if `S` is a clique whose removal increases components. -/
def IsSeparatingClique {V : Type u} (G : _root_.SimpleGraph V) (S : Set V) : Prop :=
  G.IsClique S ∧ Nat.card G.ConnectedComponent < Nat.card (G.induce Sᶜ).ConnectedComponent

/-- Unfolding characterization of `IsSeparatingClique`. -/
theorem isSeparatingClique_def {V : Type u} (G : _root_.SimpleGraph V) (S : Set V) :
    IsSeparatingClique G S ↔ G.IsClique S ∧
      Nat.card G.ConnectedComponent < Nat.card (G.induce Sᶜ).ConnectedComponent := by rfl

/-- Simp characterization of `IsSeparatingClique`. -/
@[simp, grind =] theorem isSeparatingClique_iff {V : Type u} {G : _root_.SimpleGraph V}
    {S : Set V} : IsSeparatingClique G S ↔ G.IsClique S ∧
      Nat.card G.ConnectedComponent < Nat.card (G.induce Sᶜ).ConnectedComponent := by rfl

/-- A simple graph `G` is *clique-separable* if it possesses a separating clique. -/
def IsCliqueSeparable {V : Type u} (G : _root_.SimpleGraph V) : Prop :=
  ∃ S : Set V, IsSeparatingClique G S

/-- Unfolding characterization of `IsCliqueSeparable`. -/
theorem isCliqueSeparable_def {V : Type u} (G : _root_.SimpleGraph V) :
    IsCliqueSeparable G ↔ ∃ S : Set V, IsSeparatingClique G S := by rfl

/-- Simp characterization of `IsCliqueSeparable`. -/
@[simp, grind =] theorem isCliqueSeparable_iff {V : Type u} {G : _root_.SimpleGraph V} :
    IsCliqueSeparable G ↔ ∃ S : Set V, IsSeparatingClique G S := by rfl

/-- **Whitney's Chromatic Factorization** along a separating clique `S = V₁ ∩ V₂`. -/
theorem chromaticPoly_mul_complete_of_separatingClique_cover {V : Type u} [Finite V]
    {G : _root_.SimpleGraph V} {S V₁ V₂ : Set V} (hclq : G.IsClique S)
    (hcov : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = S)
    (hedges : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)) :
    G.chromaticPolynomial * (⊤ : _root_.SimpleGraph S).chromaticPolynomial =
      (G.induce V₁).chromaticPolynomial * (G.induce V₂).chromaticPolynomial := by
  subst hinter
  exact _root_.SimpleGraph.chromaticPolynomial_mul_complete_of_clique_sep hcov hclq hedges

/-- Every separating clique `S` of a finite simple graph `G` induces a proper cover `V₁, V₂` of `V`
realizing Whitney's chromatic polynomial factorization. -/
theorem IsSeparatingClique.exists_chromatic_factorization {V : Type u} [Finite V]
    {G : _root_.SimpleGraph V} {S : Set V} (hS : IsSeparatingClique G S) :
    ∃ V₁ V₂ : Set V, S ⊂ V₁ ∧ S ⊂ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = S ∧
      (∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)) ∧
      G.chromaticPolynomial * (⊤ : _root_.SimpleGraph S).chromaticPolynomial =
        (G.induce V₁).chromaticPolynomial * (G.induce V₂).chromaticPolynomial := by
  classical
  obtain ⟨hclq, hlt⟩ := isSeparatingClique_iff.mp hS
  have _ : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun K ↦ K.ind fun v ↦ ⟨v, rfl⟩
  have _ : Finite (G.induce Sᶜ).ConnectedComponent :=
    Finite.of_surjective (G.induce Sᶜ).connectedComponentMk fun K ↦ K.ind fun v ↦ ⟨v, rfl⟩
  obtain ⟨⟨C₁⟩, _⟩ := Nat.card_pos_iff.mp (Nat.zero_lt_of_lt hlt)
  obtain ⟨⟨v₀, _⟩, _⟩ := C₁.nonempty_supp
  have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
  have _ : Nontrivial (G.induce Sᶜ).ConnectedComponent :=
    Finite.one_lt_card_iff_nontrivial.mp
      (Nat.lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)) hlt)
  obtain ⟨C₂, hC₁₂⟩ := exists_ne C₁
  let U₁ : Set V := Subtype.val '' (C₁.supp : Set ↑Sᶜ); let U₂ : Set V := Sᶜ \ U₁
  let V₁ : Set V := S ∪ U₁; let V₂ : Set V := S ∪ U₂
  obtain ⟨z₁, hz₁⟩ := C₁.nonempty_supp; obtain ⟨z₂, hz₂⟩ := C₂.nonempty_supp
  have hz₂_not : z₂.1 ∉ U₁ := fun ⟨_, hw, hwEq⟩ ↦
    hC₁₂ (ConnectedComponent.eq_of_common_vertex hz₂ (Subtype.ext hwEq.symm ▸ hw))
  have hS_ssub₁ : S ⊂ V₁ := ⟨subset_union_left, fun h ↦ z₁.2 (h (Or.inr ⟨z₁, hz₁, rfl⟩))⟩
  have hS_ssub₂ : S ⊂ V₂ := ⟨subset_union_left, fun h ↦ z₂.2 (h (Or.inr ⟨z₂.2, hz₂_not⟩))⟩
  have hcov : V₁ ∪ V₂ = Set.univ := by
    ext x; simp only [V₁, V₂, U₂, mem_union, mem_sdiff, mem_compl_iff, mem_univ, iff_true]
    exact if hxS : x ∈ S then Or.inl (Or.inl hxS)
      else if hxU : x ∈ U₁ then Or.inl (Or.inr hxU) else Or.inr (Or.inr ⟨hxS, hxU⟩)
  have hinter : V₁ ∩ V₂ = S := by
    ext x; simp only [V₁, V₂, U₂, mem_inter_iff, mem_union, mem_sdiff, mem_compl_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hxU₁ ↦ h2.elim id fun ⟨_, hnotU₁⟩ ↦ (hnotU₁ hxU₁).elim,
      fun hxS ↦ ⟨Or.inl hxS, Or.inl hxS⟩⟩
  have hedges : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
    intro x y hadj
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · exact Or.inl ⟨Or.inl hxS, Or.inl hyS⟩
    · exact if hyU : y ∈ U₁ then Or.inl ⟨Or.inl hxS, Or.inr hyU⟩
        else Or.inr ⟨Or.inl hxS, Or.inr ⟨hyS, hyU⟩⟩
    · exact if hxU : x ∈ U₁ then Or.inl ⟨Or.inr hxU, Or.inl hyS⟩
        else Or.inr ⟨Or.inr ⟨hxS, hxU⟩, Or.inl hyS⟩
    · have hcomp : (G.induce Sᶜ).connectedComponentMk ⟨x, hxS⟩ =
          (G.induce Sᶜ).connectedComponentMk ⟨y, hyS⟩ :=
        ConnectedComponent.eq.mpr (Adj.reachable hadj)
      have hiff : x ∈ U₁ ↔ y ∈ U₁ := by
        simp only [U₁, mem_image, Subtype.exists]
        exact ⟨fun ⟨_, _, hwC, rfl⟩ ↦ ⟨y, hyS, hcomp.symm.trans hwC, rfl⟩,
          fun ⟨_, _, hwC, rfl⟩ ↦ ⟨x, hxS, hcomp.trans hwC, rfl⟩⟩
      exact if hxU : x ∈ U₁ then Or.inl ⟨Or.inr hxU, Or.inr (hiff.mp hxU)⟩
        else Or.inr ⟨Or.inr ⟨hxS, hxU⟩, Or.inr ⟨hyS, mt hiff.mpr hxU⟩⟩
  exact ⟨V₁, V₂, hS_ssub₁, hS_ssub₂, hcov, hinter, hedges,
    chromaticPoly_mul_complete_of_separatingClique_cover hclq hcov hinter hedges⟩

end Papers.arxiv_2406_15746
