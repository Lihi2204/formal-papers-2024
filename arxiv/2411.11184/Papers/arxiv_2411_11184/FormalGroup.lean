module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11184.FreeLieAlgebra

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Polish

/-!
# The Formal Free Lie Group $\overline{\mathrm{Fr}}_n$, Campbell–Hausdorff, and Ree's Theorem

This module formalizes §1.4 of Yury A. Neretin, *A Lie group corresponding to the free Lie algebra
and its universality* (`arXiv:2411.11184`): the Campbell–Hausdorff theorem (Theorem 1.2), the
formal free Lie group $\overline{\mathrm{Fr}}_n$ with $g^{-1} = g^\circ$ (eq. (1.3)), Ree's
characterization (Theorem 1.3, eq. (1.4)) with the nonzero/unit-constant-term repair and
counterexample at $g = 0$, the quadratic shuffle system (eq. (1.5)), and closedness of
$\overline{\mathrm{Fr}}_n$ (Corollary 1.4).

## Main declarations

- `Papers.arxiv_2411_11184.existsUnique_bch_frComplete`: Theorem 1.2 (Campbell–Hausdorff).
- `Papers.arxiv_2411_11184.FrCompleteSet`, `Papers.arxiv_2411_11184.FrComplete`,
  `Papers.arxiv_2411_11184.inv_eq_starCirc`: the formal free Lie group $\overline{\mathrm{Fr}}_n$
  as a topological group and the inversion formula $g^{-1} = g^\circ$.
- `Papers.arxiv_2411_11184.mem_FrCompleteSet_iff_coeff_one_and_coproduct`,
  `Papers.arxiv_2411_11184.mem_FrCompleteSet_iff_coproduct`,
  `Papers.arxiv_2411_11184.zero_coproductComplete_and_notMem_FrCompleteSet`: Theorem 1.3 (Ree)
  and the $g = 0$ counterexample.
- `Papers.arxiv_2411_11184.shuffleWord`,
  `Papers.arxiv_2411_11184.tensorCoeff_coproductComplete_eq_sum_shuffleWord`,
  `Papers.arxiv_2411_11184.mem_FrCompleteSet_iff_shuffle_system`: the quadratic shuffle system
  (eq. (1.5)).
- `Papers.arxiv_2411_11184.isClosed_FrCompleteSet`: Corollary 1.4.

## Source correspondence

- §1.4 (`arXiv:2411.11184`, `main.tex:600-664`): `existsUnique_bch_frComplete`, `FrCompleteSet`,
  `FrComplete`,
  `inv_eq_starCirc`, `mem_FrCompleteSet_iff_coproduct`,
  `zero_coproductComplete_and_notMem_FrCompleteSet`, `shuffleWord`,
  `mem_FrCompleteSet_iff_shuffle_system`, `isClosed_FrCompleteSet`.

## Formalization Notes

- §1.4, Theorem 1.3 (`main.tex:629-636`, eq. (1.4)): the paper states
  $g \in \overline{\mathrm{Fr}}_n \iff \Delta g = g \otimes g$ without excluding $g = 0$ (or
  requiring $c_\emptyset = 1$), whereas $g = 0$ satisfies $\Delta 0 = 0 \otimes 0$ and
  $0 \notin \overline{\mathrm{Fr}}_n$; formalized in
  `zero_coproductComplete_and_notMem_FrCompleteSet` and repaired in
  `mem_FrCompleteSet_iff_coproduct`.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2411_11184

@[instance_reducible]
private def decidableEqWordFG (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm

attribute [local instance] decidableEqWordFG

/-! ### Campbell–Hausdorff (Theorem 1.2) and the formal free Lie group $\overline{\mathrm{Fr}}_n$ -/

/-- Theorem 1.2 (Campbell–Hausdorff): for any $x, y \in \overline{\mathfrak{fr}}_n$, there exists
a unique $z \in \overline{\mathfrak{fr}}_n$ with $\exp(x)\exp(y) = \exp(z)$. -/
theorem existsUnique_bch_frComplete {n : ℕ} {x y : AfrComplete n}
    (hx : x ∈ frComplete n) (hy : y ∈ frComplete n) :
    ∃! z : AfrComplete n, z ∈ frComplete n ∧ seriesExp x * seriesExp y = seriesExp z := by
  have hxpos := frComplete_le_AfrCompletePos hx
  have hypos := frComplete_le_AfrCompletePos hy
  have hxgl := coproductComplete_seriesExp_of_primitive hxpos (mem_frComplete_iff_coproduct.mp hx)
  have hygl := coproductComplete_seriesExp_of_primitive hypos (mem_frComplete_iff_coproduct.mp hy)
  let g := seriesExp x * seriesExp y
  have hg1 : coeff 1 g = 1 := by
    rw [coeff_mul, Finset.sum_eq_single (1, 1)]
    · simp
    · intro uv huv hne
      have hlen : wordLength uv.1 + wordLength uv.2 = 0 := by
        rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv, wordLength_one]
      exact (hne (Prod.ext (wordLength_eq_zero.mp (by omega))
        (wordLength_eq_zero.mp (by omega)))).elim
    · simp
  have hggl : coproductComplete n g = tmulComplete g g := by
    simp only [g, map_mul, hxgl, hygl, tmulComplete_mul_tmulComplete]
  refine ⟨seriesLog g, ⟨?_, (seriesExp_seriesLog hg1).symm⟩, ?_⟩
  · rw [mem_frComplete_iff_coproduct]
    exact coproductComplete_seriesLog_of_grouplike hg1 hggl
  · rintro z ⟨hz, hzg⟩
    rw [← seriesLog_seriesExp (frComplete_le_AfrCompletePos hz), ← hzg]

/-- The underlying set $\overline{\mathrm{Fr}}_n = \exp(\overline{\mathfrak{fr}}_n) \subset
\overline{\mathrm{Afr}}_n$ of the formal free Lie group. -/
def FrCompleteSet (n : ℕ) : Set (AfrComplete n) :=
  seriesExp '' (frComplete n : Set (AfrComplete n))

theorem one_mem_FrCompleteSet (n : ℕ) : (1 : AfrComplete n) ∈ FrCompleteSet n :=
  ⟨0, (frComplete n).zero_mem, seriesExp_zero n⟩

theorem mul_mem_FrCompleteSet {n : ℕ} {g h : AfrComplete n}
    (hg : g ∈ FrCompleteSet n) (hh : h ∈ FrCompleteSet n) : g * h ∈ FrCompleteSet n := by
  obtain ⟨x, hx, rfl⟩ := hg
  obtain ⟨y, hy, rfl⟩ := hh
  obtain ⟨z, ⟨hz, hxy⟩, _⟩ := existsUnique_bch_frComplete hx hy
  exact ⟨z, hz, hxy.symm⟩

theorem starCirc_mem_FrCompleteSet {n : ℕ} {g : AfrComplete n}
    (hg : g ∈ FrCompleteSet n) : starCirc g ∈ FrCompleteSet n := by
  obtain ⟨x, hx, rfl⟩ := hg
  refine ⟨-x, (frComplete n).neg_mem hx, ?_⟩
  rw [starCirc_seriesExp, starCirc_eq_neg_of_mem_frComplete hx]

theorem mul_starCirc_of_mem_FrCompleteSet {n : ℕ} {g : AfrComplete n}
    (hg : g ∈ FrCompleteSet n) : g * starCirc g = 1 := by
  obtain ⟨x, hx, rfl⟩ := hg
  rw [starCirc_seriesExp, starCirc_eq_neg_of_mem_frComplete hx]
  exact seriesExp_mul_seriesExp_neg (frComplete_le_AfrCompletePos hx)

theorem starCirc_mul_of_mem_FrCompleteSet {n : ℕ} {g : AfrComplete n}
    (hg : g ∈ FrCompleteSet n) : starCirc g * g = 1 := by
  obtain ⟨x, hx, rfl⟩ := hg
  rw [starCirc_seriesExp, starCirc_eq_neg_of_mem_frComplete hx]
  exact seriesExp_neg_mul_seriesExp (frComplete_le_AfrCompletePos hx)

theorem coeff_one_of_mem_FrCompleteSet {n : ℕ} {g : AfrComplete n}
    (hg : g ∈ FrCompleteSet n) : coeff 1 g = 1 := by
  obtain ⟨x, _, rfl⟩ := hg
  exact coeff_one_seriesExp x

theorem dilation_mem_FrCompleteSet {n : ℕ} (ξ : ℝ) {g : AfrComplete n}
    (hg : g ∈ FrCompleteSet n) : dilation ξ g ∈ FrCompleteSet n := by
  obtain ⟨x, hx, rfl⟩ := hg
  exact ⟨dilation ξ x, dilation_mem_frComplete ξ hx, (dilation_seriesExp ξ x).symm⟩

/-- The formal free Lie group $\overline{\mathrm{Fr}}_n$ as a topological group. -/
abbrev FrComplete (n : ℕ) : Type := {g : AfrComplete n // g ∈ FrCompleteSet n}

instance instGroupFrComplete (n : ℕ) : Group (FrComplete n) where
  one := ⟨1, one_mem_FrCompleteSet n⟩
  mul g h := ⟨g.1 * h.1, mul_mem_FrCompleteSet g.2 h.2⟩
  inv g := ⟨starCirc g.1, starCirc_mem_FrCompleteSet g.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (starCirc_mul_of_mem_FrCompleteSet a.2)

@[simp]
theorem FrComplete.coe_one (n : ℕ) : ((1 : FrComplete n) : AfrComplete n) = 1 := by rfl

@[simp]
theorem FrComplete.coe_mul {n : ℕ} (g h : FrComplete n) :
    ((g * h : FrComplete n) : AfrComplete n) = g.1 * h.1 := by rfl

/-- Equation (1.3) (`eq:g-circ`): inversion in $\overline{\mathrm{Fr}}_n$ is given by
$g^{-1} = g^\circ$. -/
@[simp]
theorem inv_eq_starCirc {n : ℕ} (g : FrComplete n) :
    ((g⁻¹ : FrComplete n) : AfrComplete n) = starCirc g.1 := by rfl

instance instIsTopologicalGroupFrComplete (n : ℕ) : IsTopologicalGroup (FrComplete n) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_starCirc n).comp continuous_subtype_val

/-! ### Ree's theorem (Theorem 1.3), shuffle equations (`eq:system`), and Corollary 1.4 -/

/-- Theorem 1.3 (Ree's theorem, `eq:ggg`) with unit constant term:
$g \in \overline{\mathrm{Fr}}_n \iff c_\emptyset(g) = 1 \land \Delta g = g \otimes g$. -/
theorem mem_FrCompleteSet_iff_coeff_one_and_coproduct {n : ℕ} {g : AfrComplete n} :
    g ∈ FrCompleteSet n ↔ coeff 1 g = 1 ∧ coproductComplete n g = tmulComplete g g := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨coeff_one_seriesExp x,
      coproductComplete_seriesExp_of_primitive (frComplete_le_AfrCompletePos hx)
        (mem_frComplete_iff_coproduct.mp hx)⟩
  · rintro ⟨hg1, hgl⟩
    refine ⟨seriesLog g, ?_, seriesExp_seriesLog hg1⟩
    rw [SetLike.mem_coe, mem_frComplete_iff_coproduct]
    exact coproductComplete_seriesLog_of_grouplike hg1 hgl

/-- Theorem 1.3 (Ree's theorem, `eq:ggg`), nonzero form:
$g \in \overline{\mathrm{Fr}}_n \iff g \neq 0 \land \Delta g = g \otimes g$. -/
theorem mem_FrCompleteSet_iff_coproduct {n : ℕ} {g : AfrComplete n} :
    g ∈ FrCompleteSet n ↔ g ≠ 0 ∧ coproductComplete n g = tmulComplete g g := by
  rw [mem_FrCompleteSet_iff_coeff_one_and_coproduct]
  refine ⟨fun ⟨hg1, hgl⟩ ↦ ⟨fun h0 ↦ by simp [h0] at hg1, hgl⟩, fun ⟨hne, hgl⟩ ↦ ⟨?_, hgl⟩⟩
  have hex : ∃ α : Word n, coeff α g ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by ext α; simp [hall α])
  obtain ⟨α, hα⟩ := hex
  have h1α := congrArg (tensorCoeff (1 : Word n) α) hgl
  rw [tensorCoeff_tmulComplete, tensorCoeff_coproductComplete] at h1α
  have hcard : Nat.card {I : Finset (Fin (wordLength α)) //
      subword α I = 1 ∧ subword α Iᶜ = α} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    refine ⟨⟨∅, by simp⟩, fun ⟨I, hI1, _⟩ ↦ Subtype.ext ?_⟩
    have hcard0 : I.card = 0 := by
      rw [← wordLength_subword α I, hI1, wordLength_one]
    exact Finset.card_eq_zero.mp hcard0
  have hsum : ∑ μ ∈ finiteWordsOfLength n (wordLength (1 : Word n) + wordLength α),
      coeff μ g * (Nat.card {I : Finset (Fin (wordLength μ)) //
        subword μ I = 1 ∧ subword μ Iᶜ = α} : ℝ) = coeff α g := by
    rw [Finset.sum_eq_single α]
    · rw [hcard, Nat.cast_one, mul_one]
    · intro μ _ hne_μ
      have h0 : Nat.card {I : Finset (Fin (wordLength μ)) //
          subword μ I = 1 ∧ subword μ Iᶜ = α} = 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨I, hI1, hI2⟩ ↦ hne_μ ?_⟩
        have hI0 : I = ∅ :=
          Finset.card_eq_zero.mp (by rw [← wordLength_subword μ I, hI1, wordLength_one])
        rw [hI0, Finset.compl_empty, subword_univ] at hI2
        exact hI2
      rw [h0, Nat.cast_zero, mul_zero]
    · intro hnot
      exact (hnot (mem_finiteWordsOfLength.mpr (by simp))).elim
  rw [hsum] at h1α
  have hmul : (coeff 1 g - 1) * coeff α g = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hα)

/-- Source erratum witness for Theorem 1.3 (`arXiv:2411.11184`, `main.tex:629-636`, eq. (1.4)):
$g = 0$ satisfies $\Delta 0 = 0 \otimes 0$, yet $0 \notin \overline{\mathrm{Fr}}_n$. -/
theorem zero_coproductComplete_and_notMem_FrCompleteSet (n : ℕ) :
    coproductComplete n 0 = tmulComplete 0 0 ∧ (0 : AfrComplete n) ∉ FrCompleteSet n := by
  refine ⟨by simp, fun h0 ↦ ?_⟩
  have hc := coeff_one_of_mem_FrCompleteSet h0
  simp at hc

private def shuffleLetter {n : ℕ} (α β : Word n)
    (I : Finset (Fin (wordLength α + wordLength β))) (hI : I.card = wordLength α)
    (k : Fin (wordLength α + wordLength β)) : Fin n :=
  if hk : k ∈ I then
    α.toList.get (((I.orderIsoOfFin hI).symm ⟨k, hk⟩).cast (wordLength_def α))
  else
    have hIc : Iᶜ.card = wordLength β := by
      have hcard := Finset.card_add_card_compl I
      simp only [Fintype.card_fin] at hcard
      omega
    β.toList.get (((Iᶜ.orderIsoOfFin hIc).symm ⟨k, Finset.mem_compl.mpr hk⟩).cast
      (wordLength_def β))

/-- The unique shuffle $\mu(I)$ of $\alpha$ and $\beta$ placing $\alpha$ on positions
$I \subseteq \{0, \dots, |\alpha| + |\beta| - 1\}$ (with $|I| = |\alpha|$) and $\beta$ on $I^c$. -/
def shuffleWord {n : ℕ} (α β : Word n)
    (I : Finset (Fin (wordLength α + wordLength β))) (hI : I.card = wordLength α) : Word n :=
  FreeMonoid.ofList ((List.finRange (wordLength α + wordLength β)).map (shuffleLetter α β I hI))

@[simp]
theorem wordLength_shuffleWord {n : ℕ} (α β : Word n)
    (I : Finset (Fin (wordLength α + wordLength β))) (hI : I.card = wordLength α) :
    wordLength (shuffleWord α β I hI) = wordLength α + wordLength β := by
  rw [wordLength_def, shuffleWord, FreeMonoid.toList_ofList, List.length_map, List.length_finRange]

private theorem filter_finRange_eq_map_orderIsoOfFin {m k : ℕ} (I : Finset (Fin m))
    (hI : I.card = k) :
    (List.finRange m).filter (· ∈ I) =
      (List.finRange k).map fun r ↦ (I.orderIsoOfFin hI r).1 := by
  have h1_sorted : ((List.finRange m).filter (· ∈ I)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange m).filter _
  have h2_sorted : ((List.finRange k).map fun r ↦ (I.orderIsoOfFin hI r).1).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange k).imp fun {a b} hab ↦ (I.orderIsoOfFin hI).strictMono hab
  have hperm : ((List.finRange m).filter (· ∈ I)).Perm
      ((List.finRange k).map fun r ↦ (I.orderIsoOfFin hI r).1) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) ?_).mpr fun x ↦ ?_
    · exact h2_sorted.imp fun h ↦ ne_of_lt h
    · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      constructor
      · intro hx
        exact ⟨(I.orderIsoOfFin hI).symm ⟨x, hx⟩, by simp⟩
      · rintro ⟨r, rfl⟩
        exact (I.orderIsoOfFin hI r).2
  exact List.Perm.eq_of_pairwise' (h1_sorted.imp le_of_lt) (h2_sorted.imp le_of_lt) hperm

theorem subword_shuffleWord {n : ℕ} (α β : Word n)
    (I : Finset (Fin (wordLength α + wordLength β))) (hI : I.card = wordLength α) :
    subword (shuffleWord α β I hI)
      (I.map (finCongr (wordLength_shuffleWord α β I hI).symm).toEmbedding) = α := by
  apply FreeMonoid.ext
  rw [toList_subword]
  have hlen := wordLength_shuffleWord α β I hI
  have hsub : ∀ (m : ℕ) (hm : m = wordLength α + wordLength β)
      (J : Finset (Fin m)) (hJ : J = I.map (finCongr hm.symm).toEmbedding),
      ((List.finRange m).filter (· ∈ J)).map (fun i ↦
        ((List.finRange (wordLength α + wordLength β)).map (shuffleLetter α β I hI)).get
          (i.cast (by simp [hm]))) = α.toList := by
    rintro _ rfl _ rfl
    have hJI : I.map (finCongr rfl).toEmbedding = I := by ext x; simp
    rw [hJI, filter_finRange_eq_map_orderIsoOfFin I hI, List.map_map]
    refine List.ext_getElem (by simp [wordLength_def]) fun r hr1 hr2 ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, List.get_eq_getElem,
      Fin.val_cast, Fin.cast_mk, Fin.eta]
    have hmem : (I.orderIsoOfFin hI ⟨r, by simpa using hr1⟩).1 ∈ I :=
      (I.orderIsoOfFin hI ⟨r, by simpa using hr1⟩).2
    simp only [shuffleLetter, dite_eq_left hmem, Subtype.coe_eta, OrderIso.symm_apply_apply,
      List.get_eq_getElem, Fin.val_cast]
  simpa only [shuffleWord, FreeMonoid.toList_ofList] using hsub _ hlen _ rfl

theorem subword_shuffleWord_compl {n : ℕ} (α β : Word n)
    (I : Finset (Fin (wordLength α + wordLength β))) (hI : I.card = wordLength α) :
    subword (shuffleWord α β I hI)
      (I.map (finCongr (wordLength_shuffleWord α β I hI).symm).toEmbedding)ᶜ = β := by
  apply FreeMonoid.ext
  rw [toList_subword]
  have hlen := wordLength_shuffleWord α β I hI
  have hIc : Iᶜ.card = wordLength β := by
    have hcard := Finset.card_add_card_compl I
    simp only [Fintype.card_fin] at hcard
    omega
  have hsub : ∀ (m : ℕ) (hm : m = wordLength α + wordLength β)
      (J : Finset (Fin m)) (hJ : J = (I.map (finCongr hm.symm).toEmbedding)ᶜ),
      ((List.finRange m).filter (· ∈ J)).map (fun i ↦
        ((List.finRange (wordLength α + wordLength β)).map (shuffleLetter α β I hI)).get
          (i.cast (by simp [hm]))) = β.toList := by
    rintro _ rfl _ rfl
    have hJI : (I.map (finCongr rfl).toEmbedding)ᶜ = Iᶜ := by ext x; simp
    rw [hJI, filter_finRange_eq_map_orderIsoOfFin Iᶜ hIc, List.map_map]
    refine List.ext_getElem (by simp [wordLength_def]) fun r hr1 hr2 ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, List.get_eq_getElem,
      Fin.val_cast, Fin.cast_mk, Fin.eta]
    have hnot : (Iᶜ.orderIsoOfFin hIc ⟨r, by simpa using hr1⟩).1 ∉ I :=
      Finset.mem_compl.mp (Iᶜ.orderIsoOfFin hIc ⟨r, by simpa using hr1⟩).2
    simp only [shuffleLetter, dite_eq_right hnot, Subtype.coe_eta, OrderIso.symm_apply_apply,
      List.get_eq_getElem, Fin.val_cast]
  simpa only [shuffleWord, FreeMonoid.toList_ofList] using hsub _ hlen _ rfl

private theorem eq_shuffleWord_of_subword {n : ℕ} {α β μ : Word n}
    (hlen : wordLength μ = wordLength α + wordLength β)
    (J : Finset (Fin (wordLength μ)))
    (h1 : subword μ J = α) (h2 : subword μ Jᶜ = β) :
    let I : Finset (Fin (wordLength α + wordLength β)) := J.map (finCongr hlen).toEmbedding
    have hI : I.card = wordLength α := by
      simp [I, ← wordLength_subword μ J, h1]
    μ = shuffleWord α β I hI := by
  intro I hI
  have hIc : Iᶜ.card = wordLength β := by
    have hcard := Finset.card_add_card_compl I
    simp only [Fintype.card_fin] at hcard
    omega
  apply FreeMonoid.ext
  rw [shuffleWord, FreeMonoid.toList_ofList]
  refine List.ext_getElem (by rw [← wordLength_def, hlen, List.length_map, List.length_finRange])
    fun k hk1 hk2 ↦ ?_
  have hk_lt : k < wordLength α + wordLength β := by simpa using hk2
  rw [List.getElem_map, List.getElem_finRange]
  let kf : Fin (wordLength α + wordLength β) := ⟨k, hk_lt⟩
  change μ.toList[k] = shuffleLetter α β I hI kf
  have hsub_get : ∀ (S : Finset (Fin (wordLength μ))) (w : Word n) (hw : subword μ S = w)
      (hS : S.card = wordLength w) (r : Fin (wordLength w)),
      w.toList.get (r.cast (wordLength_def w)) =
        μ.toList.get ((S.orderIsoOfFin hS r).1.cast (wordLength_def μ)) := by
    intro S w hw hS r
    have hlist := congrArg FreeMonoid.toList hw
    rw [toList_subword, filter_finRange_eq_map_orderIsoOfFin S hS, List.map_map] at hlist
    have hr : r.1 < w.toList.length := by rw [← wordLength_def]; exact r.2
    have hget := congrArg (fun l : List (Fin n) ↦ l[r.1]?) hlist
    have hlen_l : (((List.finRange (wordLength w)).map
        ((fun i : Fin (wordLength μ) ↦ μ.toList.get (i.cast (wordLength_def μ))) ∘
          fun r ↦ (S.orderIsoOfFin hS r).1)).length) = wordLength w := by simp
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hr] at hget
    have hval := Option.some.inj hget
    simpa [List.get_eq_getElem] using hval.symm
  by_cases hkI : kf ∈ I
  · simp only [shuffleLetter, dite_eq_left hkI]
    have hJ : J.card = wordLength α := by rw [← wordLength_subword μ J, h1]
    rw [hsub_get J α h1 hJ]
    have heq : (J.orderIsoOfFin hJ ((I.orderIsoOfFin hI).symm ⟨kf, hkI⟩)).1.1 = k := by
      have hmap : ∀ r : Fin (wordLength α),
          ((J.orderIsoOfFin hJ r).1.1) = ((I.orderIsoOfFin hI r).1.1) := by
        intro r
        have hlist : (List.finRange (wordLength α)).map (fun r ↦ (J.orderIsoOfFin hJ r).1.1) =
            (List.finRange (wordLength α)).map (fun r ↦ (I.orderIsoOfFin hI r).1.1) := by
          have h1s := filter_finRange_eq_map_orderIsoOfFin J hJ
          have h2s := filter_finRange_eq_map_orderIsoOfFin I hI
          have hvals : ((List.finRange (wordLength μ)).filter (· ∈ J)).map Fin.val =
              ((List.finRange (wordLength α + wordLength β)).filter (· ∈ I)).map Fin.val := by
            have hcongr : ∀ (m : ℕ) (hm : m = wordLength α + wordLength β) (S : Finset (Fin m)),
                ((List.finRange m).filter (· ∈ S)).map Fin.val =
                ((List.finRange (wordLength α + wordLength β)).filter
                  (· ∈ S.map (finCongr hm).toEmbedding)).map Fin.val := by
              rintro _ rfl S
              congr 1
              refine List.filter_congr fun i _ ↦ by simp [finCongr]
            exact hcongr _ hlen J
          rw [h1s, h2s, List.map_map, List.map_map] at hvals
          exact hvals
        have hget := congrArg (fun l : List ℕ ↦ l[r.1]?) hlist
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
        simpa using Option.some.inj hget
      rw [hmap, OrderIso.apply_symm_apply]
    simp only [List.get_eq_getElem, Fin.val_cast, heq]
  · simp only [shuffleLetter, dite_eq_right hkI]
    have hJc : Jᶜ.card = wordLength β := by rw [← wordLength_subword μ Jᶜ, h2]
    rw [hsub_get Jᶜ β h2 hJc]
    have hIc_eq : Iᶜ = Jᶜ.map (finCongr hlen).toEmbedding := by
      ext x
      simp only [I, Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hx
        refine ⟨(finCongr hlen).symm x, fun hmem ↦ hx ⟨(finCongr hlen).symm x, hmem, by simp⟩,
          by simp⟩
      · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
        exact hy ((finCongr hlen).injective hzy ▸ hz)
    have heq : (Jᶜ.orderIsoOfFin hJc
        ((Iᶜ.orderIsoOfFin hIc).symm ⟨kf, Finset.mem_compl.mpr hkI⟩)).1.1 = k := by
      have hmap : ∀ r : Fin (wordLength β),
          ((Jᶜ.orderIsoOfFin hJc r).1.1) = ((Iᶜ.orderIsoOfFin hIc r).1.1) := by
        intro r
        have hlist : (List.finRange (wordLength β)).map (fun r ↦ (Jᶜ.orderIsoOfFin hJc r).1.1) =
            (List.finRange (wordLength β)).map (fun r ↦ (Iᶜ.orderIsoOfFin hIc r).1.1) := by
          have h1s := filter_finRange_eq_map_orderIsoOfFin Jᶜ hJc
          have h2s := filter_finRange_eq_map_orderIsoOfFin Iᶜ hIc
          have hvals : ((List.finRange (wordLength μ)).filter (· ∈ Jᶜ)).map Fin.val =
              ((List.finRange (wordLength α + wordLength β)).filter (· ∈ Iᶜ)).map Fin.val := by
            rw [hIc_eq]
            have hcongr : ∀ (m : ℕ) (hm : m = wordLength α + wordLength β) (S : Finset (Fin m)),
                ((List.finRange m).filter (· ∈ S)).map Fin.val =
                ((List.finRange (wordLength α + wordLength β)).filter
                  (· ∈ S.map (finCongr hm).toEmbedding)).map Fin.val := by
              rintro _ rfl S
              congr 1
              refine List.filter_congr fun i _ ↦ by simp [finCongr]
            exact hcongr _ hlen Jᶜ
          rw [h1s, h2s, List.map_map, List.map_map] at hvals
          exact hvals
        have hget := congrArg (fun l : List ℕ ↦ l[r.1]?) hlist
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
        simpa using Option.some.inj hget
      rw [hmap, OrderIso.apply_symm_apply]
    simp only [List.get_eq_getElem, Fin.val_cast, heq]

/-- Coefficient of $\omega^\alpha \otimes \omega^\beta$ in $\Delta(g)$ expressed directly as the
sum $\sum_I c_{\mu(I)}$ over $|\alpha|$-element subsets $I \subseteq \{0, \dots,
|\alpha| + |\beta| - 1\}$ (`eq:system`). -/
theorem tensorCoeff_coproductComplete_eq_sum_shuffleWord {n : ℕ} (α β : Word n)
    (g : AfrComplete n) :
    tensorCoeff α β (coproductComplete n g) =
      ∑ I ∈ ((Finset.univ : Finset (Fin (wordLength α + wordLength β))).powersetCard
        (wordLength α)).attach,
        coeff (shuffleWord α β I.1 (Finset.mem_powersetCard.mp I.2).2) g := by
  classical
  rw [tensorCoeff_coproductComplete]
  have hcard_eq : ∀ μ ∈ finiteWordsOfLength n (wordLength α + wordLength β),
      (Nat.card {J : Finset (Fin (wordLength μ)) // subword μ J = α ∧ subword μ Jᶜ = β} : ℝ) =
      ∑ I ∈ ((Finset.univ : Finset (Fin (wordLength α + wordLength β))).powersetCard
        (wordLength α)).attach,
        if shuffleWord α β I.1 (Finset.mem_powersetCard.mp I.2).2 = μ then (1 : ℝ) else 0 := by
    intro μ hμ
    have hlen : wordLength μ = wordLength α + wordLength β := mem_finiteWordsOfLength.mp hμ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    have hsum1 : ∑ J : Finset (Fin (wordLength μ)),
        ((if subword μ J = α ∧ subword μ Jᶜ = β then 1 else 0 : ℕ) : ℝ) =
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin (wordLength μ)))).filter
        (fun J ↦ subword μ J = α ∧ subword μ Jᶜ = β), (1 : ℝ) := by
      simp
    have hsum2 : ∑ I ∈ ((Finset.univ : Finset (Fin (wordLength α + wordLength β))).powersetCard
          (wordLength α)).attach,
          (if shuffleWord α β I.1 (Finset.mem_powersetCard.mp I.2).2 = μ then (1 : ℝ) else 0) =
        ∑ I ∈ (((Finset.univ : Finset (Fin (wordLength α + wordLength β))).powersetCard
          (wordLength α)).attach).filter
          (fun I ↦ shuffleWord α β I.1 (Finset.mem_powersetCard.mp I.2).2 = μ), (1 : ℝ) := by
      simp
    rw [hsum1, hsum2]
    refine Finset.sum_nbij'
      (fun J ↦ if hJ : subword μ J = α ∧ subword μ Jᶜ = β then
        ⟨J.map (finCongr hlen).toEmbedding, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by simp [← wordLength_subword μ J, hJ.1]⟩⟩
        else
          ⟨(Finset.univ.filter fun i : Fin (wordLength α + wordLength β) ↦ i.1 < wordLength α),
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              have hcard : (Finset.univ.filter fun i : Fin (wordLength α + wordLength β) ↦
                  i.1 < wordLength α).card = wordLength α := by
                have hbij : (Finset.univ.filter fun i : Fin (wordLength α + wordLength β) ↦
                    i.1 < wordLength α) =
                    Finset.univ.map ⟨fun r : Fin (wordLength α) ↦ Fin.castAdd (wordLength β) r,
                      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
                  constructor
                  · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
                  · rintro ⟨r, rfl⟩; exact r.2
                rw [hbij, Finset.card_map, Finset.card_fin]
              exact hcard⟩⟩)
      (fun I ↦ I.1.map (finCongr hlen.symm).toEmbedding)
      (fun J hJ ↦ ?_) (fun I hI ↦ ?_) (fun J hJ ↦ ?_) (fun I hI ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hJ ⊢
      refine ⟨Finset.mem_attach _ _, ?_⟩
      simp only [dite_eq_left hJ.2]
      exact (eq_shuffleWord_of_subword hlen J hJ.2.1 hJ.2.2).symm
    · rw [Finset.mem_filter] at hI ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsh := hI.2
      have hcard := (Finset.mem_powersetCard.mp I.2).2
      have hsub1 := subword_shuffleWord α β I.1 hcard
      have hsub2 := subword_shuffleWord_compl α β I.1 hcard
      subst hsh
      exact ⟨hsub1, hsub2⟩
    · rw [Finset.mem_filter] at hJ
      simp only [dite_eq_left hJ.2]
      ext x
      simp [finCongr]
    · rw [Finset.mem_filter] at hI
      have hsh := hI.2
      have hcard := (Finset.mem_powersetCard.mp I.2).2
      have hcond : subword μ (I.1.map (finCongr hlen.symm).toEmbedding) = α ∧
          subword μ (I.1.map (finCongr hlen.symm).toEmbedding)ᶜ = β := by
        subst hsh
        exact ⟨subword_shuffleWord α β I.1 hcard, subword_shuffleWord_compl α β I.1 hcard⟩
      simp only [dite_eq_left hcond]
      apply Subtype.ext
      ext x
      simp [finCongr]
  calc ∑ μ ∈ finiteWordsOfLength n (wordLength α + wordLength β),
        coeff μ g * (Nat.card {J : Finset (Fin (wordLength μ)) //
          subword μ J = α ∧ subword μ Jᶜ = β} : ℝ)
      = ∑ μ ∈ finiteWordsOfLength n (wordLength α + wordLength β),
          ∑ I ∈ ((Finset.univ : Finset (Fin (wordLength α + wordLength β))).powersetCard
            (wordLength α)).attach,
            if shuffleWord α β I.1 (Finset.mem_powersetCard.mp I.2).2 = μ then
              coeff μ g else 0 := by
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        rw [hcard_eq μ hμ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> ring
    _ = ∑ I ∈ ((Finset.univ : Finset (Fin (wordLength α + wordLength β))).powersetCard
          (wordLength α)).attach,
          ∑ μ ∈ finiteWordsOfLength n (wordLength α + wordLength β),
            if shuffleWord α β I.1 (Finset.mem_powersetCard.mp I.2).2 = μ then
              coeff μ g else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.sum_eq_single (shuffleWord α β I.1 (Finset.mem_powersetCard.mp I.2).2)]
        · simp
        · intro μ _ hne; exact ite_eq_right (Ne.symm hne)
        · intro hnot
          exact (hnot (mem_finiteWordsOfLength.mpr (wordLength_shuffleWord α β I.1 _))).elim

/-- Equation (1.5) (`eq:system`): characterization of $\overline{\mathrm{Fr}}_n$ by the quadratic
shuffle equations $c_\alpha c_\beta = \sum_I c_{\mu(I)}$ (with $g \neq 0$). -/
theorem mem_FrCompleteSet_iff_shuffle_system {n : ℕ} {g : AfrComplete n} :
    g ∈ FrCompleteSet n ↔ g ≠ 0 ∧ ∀ α β : Word n,
      coeff α g * coeff β g =
        ∑ I ∈ ((Finset.univ : Finset (Fin (wordLength α + wordLength β))).powersetCard
          (wordLength α)).attach,
          coeff (shuffleWord α β I.1 (Finset.mem_powersetCard.mp I.2).2) g := by
  rw [mem_FrCompleteSet_iff_coproduct]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hgl α β
    have hc := congrArg (tensorCoeff α β) hgl
    rw [tensorCoeff_tmulComplete, tensorCoeff_coproductComplete_eq_sum_shuffleWord] at hc
    exact hc.symm
  · intro hsys
    ext α β
    rw [tensorCoeff_tmulComplete, tensorCoeff_coproductComplete_eq_sum_shuffleWord]
    exact (hsys α β).symm

/-- Corollary 1.4: the formal free Lie group $\overline{\mathrm{Fr}}_n$ is closed in
$\overline{\mathrm{Afr}}_n$. -/
theorem isClosed_FrCompleteSet (n : ℕ) : IsClosed (FrCompleteSet n) := by
  have heq : FrCompleteSet n =
      {g | coeff 1 g = 1} ∩ {g | coproductComplete n g = tmulComplete g g} := by
    ext g
    exact mem_FrCompleteSet_iff_coeff_one_and_coproduct
  rw [heq]
  exact (isClosed_eq (continuous_coeff 1) continuous_const).inter
    (isClosed_eq (continuous_coproductComplete n)
      (continuous_tmulComplete.comp (continuous_id.prodMk continuous_id)))

instance instPolishSpaceFrComplete (n : ℕ) : PolishSpace (FrComplete n) :=
  (isClosed_FrCompleteSet n).polishSpace

end Papers.arxiv_2411_11184
