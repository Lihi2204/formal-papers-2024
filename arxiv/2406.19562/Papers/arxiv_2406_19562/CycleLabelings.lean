module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19562.FamiliesCycles
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Counting Labelings of Cycle Graphs with Top Pinnacle Set

This module formalizes the final theorem of Section 6 of Bozeman, Cheng, Harris, Lasinis, and
Walker, *The Pinnacle Sets of a Graph* (`arXiv:2406.19562`), under standard Lean axioms:

1. **Top pinnacle set on `C_n`**: `isPinnacleSet_cycleGraph_topPinnacleSet`, showing that
   `topPinnacleSet n k = {n - k + 1, ..., n}` is a pinnacle set of `C_n` for `3 ≤ n` and
   `1 ≤ k ≤ n / 2`.
2. **Cyclic rotation and independent-set gap decomposition**: `cycleRotIso`, `topCycleVertex`,
   `NoComplPinnacle`, `NoInteriorPeak`, and `NoGapInteriorPeak`, reducing labelings realizing
   `topPinnacleSet n k` to cyclic rotations (`n` choices), permutations of the `k - 1` non-maximum
   pinnacles (`(k - 1)!` choices), positive compositions `K ∈ posCompositionsOfLength k (n - k)`
   encoding gap sizes, multinomial assignments of non-pinnacle labels to gaps, and `2 ^ (m - 1)`
   interior-peak-free permutations within each gap of size `m`.
3. **Final enumeration theorem**: `card_labelings_cycleGraph_topPinnacleSet`, proving the closed
   formula `(k - 1)! * n * 2 ^ (n - 2 * k) * ∑_{K ∈ posCompositionsOfLength k (n - k)}
   multinomial K`, together with concrete checks at `(n, k) = (4, 2)` (`8`) and `(5, 2)` (`60`).

## Main declarations

- `Papers.arxiv_2406_19562.isPinnacleSet_cycleGraph_topPinnacleSet`
- `Papers.arxiv_2406_19562.cycleRotIso`, `Papers.arxiv_2406_19562.topCycleVertex`
- `Papers.arxiv_2406_19562.NoComplPinnacle`, `Papers.arxiv_2406_19562.NoInteriorPeak`,
  `Papers.arxiv_2406_19562.NoGapInteriorPeak`
- `Papers.arxiv_2406_19562.card_labelings_cycleGraph_topPinnacleSet`,
  `Papers.arxiv_2406_19562.cycle_topPinnacleSet_labelings_checks`

## Source correspondence

Corresponds to `mainarxiv.tex` (`arXiv:2406.19562v1`), Section 6,
Final Theorem (lines 2112–2141).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

open scoped Nat

/-! ### Counting Labelings of `C_n` with Top Pinnacle Set `[n - k + 1, n]` -/

section CycleTopPinnacleLabelings

/-- For `3 ≤ n` and `1 ≤ k ≤ n / 2`, `topPinnacleSet n k = {n - k + 1, ..., n}` is a pinnacle
set of `C_n`. -/
theorem isPinnacleSet_cycleGraph_topPinnacleSet {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n / 2) : IsPinnacleSet (SimpleGraph.cycleGraph n) (topPinnacleSet n k) := by
  have hcard : (topPinnacleSet n k).card = k := card_topPinnacleSet (by omega)
  rw [isPinnacleSet_cycleGraph_iff hn hk1 hk (topPinnacleSet_subset_Icc n k) hcard]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [topPinnacleSet_orderEmbOfFin (by omega)]; omega
  · rw [topPinnacleSet_orderEmbOfFin (by omega)]; dsimp; omega

private lemma vertexLabeling_ext {V : Type*} [Fintype V] {lam₁ lam₂ : VertexLabeling V}
    (h : ∀ v, labelVal lam₁ v = labelVal lam₂ v) : lam₁ = lam₂ := by
  ext v; have hv := h v; rw [labelVal_def, labelVal_def] at hv; omega

/-- Cyclic rotation automorphism `v ↦ v + r` of `SimpleGraph.cycleGraph n`. -/
def cycleRotIso (n : ℕ) [NeZero n] (r : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toEquiv := Equiv.addRight r
  map_rel_iff' := by intro a b; simp [SimpleGraph.cycleGraph_adj']

private lemma cycleRotIso_apply (n : ℕ) [NeZero n] (r x : Fin n) :
    (cycleRotIso n r) x = x + r := rfl

/-- Distinguished top vertex `n - 1` (representing `v_n` on `Fin n`) for fixing cyclic
rotations. -/
def topCycleVertex (n : ℕ) (hn : 1 ≤ n) : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

private noncomputable def cycleRotEquiv {n k : ℕ} (hn : 1 ≤ n) :
    {lam : VertexLabeling (Fin n) //
        pinnacleSet (SimpleGraph.cycleGraph n) lam = topPinnacleSet n k} ≃
      Fin n × {lam : VertexLabeling (Fin n) //
          pinnacleSet (SimpleGraph.cycleGraph n) lam = topPinnacleSet n k ∧
            labelVal lam (topCycleVertex n hn) = n} :=
  let _inst : NeZero n := ⟨by omega⟩
  { toFun := fun lam ↦
      let r := vertexOfLabel lam.1 hn (by rw [Fintype.card_fin]) - topCycleVertex n hn
      let lam₀ := relabelEquiv (cycleRotIso n r).toEquiv lam.1
      ⟨r, ⟨lam₀, by dsimp only [lam₀]; rw [pinnacleSet_relabelEquiv, lam.2], by
        dsimp only [lam₀]; rw [labelVal_relabelEquiv]
        change labelVal lam.1 ((cycleRotIso n r) (topCycleVertex n hn)) = n
        rw [cycleRotIso_apply, add_sub_cancel]
        exact labelVal_vertexOfLabel lam.1 hn (by rw [Fintype.card_fin])⟩⟩
    invFun := fun p ↦ ⟨relabelEquiv (cycleRotIso n (-p.1)).toEquiv p.2.1,
      by rw [pinnacleSet_relabelEquiv, p.2.2.1]⟩
    left_inv := fun lam ↦ by
      apply Subtype.ext; apply vertexLabeling_ext; intro w; rw [labelVal_relabelEquiv]
      change labelVal (relabelEquiv (cycleRotIso n _).toEquiv lam.1) ((cycleRotIso n _) w) = _
      rw [labelVal_relabelEquiv]
      change labelVal lam.1 ((cycleRotIso n _) ((cycleRotIso n _) w)) = _
      rw [cycleRotIso_apply, cycleRotIso_apply, neg_add_cancel_right]
    right_inv := fun ⟨r, ⟨lam₀, hpin, htop⟩⟩ ↦ by
      let lam := relabelEquiv (cycleRotIso n (-r)).toEquiv lam₀
      have hv : vertexOfLabel lam hn (by rw [Fintype.card_fin]) = topCycleVertex n hn + r := by
        rw [vertexOfLabel_eq_iff, labelVal_relabelEquiv]
        change labelVal lam₀ ((cycleRotIso n (-r)) (topCycleVertex n hn + r)) = n
        rw [cycleRotIso_apply, add_neg_cancel_right]; exact htop
      refine Prod.ext (by dsimp only; rw [hv, add_sub_cancel_left])
        (Subtype.ext (vertexLabeling_ext fun w ↦ ?_))
      dsimp only; rw [labelVal_relabelEquiv]
      change labelVal lam ((cycleRotIso n (vertexOfLabel lam hn _ - topCycleVertex n hn)) w) = _
      rw [hv, add_sub_cancel_left, cycleRotIso_apply, labelVal_relabelEquiv]
      change labelVal lam₀ ((cycleRotIso n (-r)) (w + r)) = _
      rw [cycleRotIso_apply, add_neg_cancel_right] }

/-- Predicate asserting that no vertex in `Iᶜ` is a pinnacle in a bijection `g : ↑(Iᶜ) ≃ Fin s`
(every `v ∈ Iᶜ` either has a neighbor in `I` or a neighbor in `Iᶜ` with larger `g`-value). -/
def NoComplPinnacle {n s : ℕ} (I : Finset (Fin n)) (g : ↑(Iᶜ : Finset (Fin n)) ≃ Fin s) : Prop :=
  ∀ v : ↑(Iᶜ : Finset (Fin n)), (∃ w ∈ I, (SimpleGraph.cycleGraph n).Adj v.1 w) ∨
    (∃ w : ↑(Iᶜ : Finset (Fin n)), (SimpleGraph.cycleGraph n).Adj v.1 w.1 ∧ g v < g w)

private noncomputable def lsetZeroInvVal {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (I : Finset (Fin n)) (π : ↑(I.erase (topCycleVertex n hn)) ≃ Fin (k - 1))
    (g : ↑(Iᶜ : Finset (Fin n)) ≃ Fin (n - k)) (v : Fin n) : Fin (Fintype.card (Fin n)) :=
  if hv_top : v = topCycleVertex n hn then ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
  else if hv_I : v ∈ I then
    ⟨n - k + (π ⟨v, Finset.mem_erase.mpr ⟨hv_top, hv_I⟩⟩).1, by rw [Fintype.card_fin]; omega⟩
  else ⟨(g ⟨v, Finset.mem_compl.mpr hv_I⟩).1, by rw [Fintype.card_fin]; omega⟩

private noncomputable def lsetZeroInvVerts {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (I : Finset (Fin n)) (π : ↑(I.erase (topCycleVertex n hn)) ≃ Fin (k - 1))
    (g : ↑(Iᶜ : Finset (Fin n)) ≃ Fin (n - k)) : VertexLabeling (Fin n) :=
  Equiv.ofBijective (lsetZeroInvVal hn hk hkn I π g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u v huv ↦ by
      have hval := congrArg Fin.val huv; dsimp only [lsetZeroInvVal] at hval
      by_cases hu1 : u = topCycleVertex n hn <;> by_cases hv1 : v = topCycleVertex n hn
      · exact hu1.trans hv1.symm
      · rw [dite_eq_left hu1, dite_eq_right hv1] at hval; by_cases hv2 : v ∈ I
        · rw [dite_eq_left hv2] at hval
          have := (π ⟨v, Finset.mem_erase.mpr ⟨hv1, hv2⟩⟩).isLt; dsimp at hval; omega
        · rw [dite_eq_right hv2] at hval
          have := (g ⟨v, Finset.mem_compl.mpr hv2⟩).isLt; dsimp at hval; omega
      · rw [dite_eq_right hu1, dite_eq_left hv1] at hval; by_cases hu2 : u ∈ I
        · rw [dite_eq_left hu2] at hval
          have := (π ⟨u, Finset.mem_erase.mpr ⟨hu1, hu2⟩⟩).isLt; dsimp at hval; omega
        · rw [dite_eq_right hu2] at hval
          have := (g ⟨u, Finset.mem_compl.mpr hu2⟩).isLt; dsimp at hval; omega
      · rw [dite_eq_right hu1, dite_eq_right hv1] at hval
        by_cases hu2 : u ∈ I <;> by_cases hv2 : v ∈ I
        · rw [dite_eq_left hu2, dite_eq_left hv2] at hval; dsimp at hval
          have hpeq : (π ⟨u, Finset.mem_erase.mpr ⟨hu1, hu2⟩⟩).1 =
              (π ⟨v, Finset.mem_erase.mpr ⟨hv1, hv2⟩⟩).1 := (by omega)
          exact congrArg Subtype.val (π.injective (Fin.ext hpeq))
        · rw [dite_eq_left hu2, dite_eq_right hv2] at hval
          have := (g ⟨v, Finset.mem_compl.mpr hv2⟩).isLt; dsimp at hval; omega
        · rw [dite_eq_right hu2, dite_eq_left hv2] at hval
          have := (g ⟨u, Finset.mem_compl.mpr hu2⟩).isLt; dsimp at hval; omega
        · rw [dite_eq_right hu2, dite_eq_right hv2] at hval; dsimp at hval
          exact congrArg Subtype.val (g.injective (Fin.ext hval)), by simp⟩)

private lemma labelVal_lsetZeroInvVerts {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (I : Finset (Fin n)) (hI_top : topCycleVertex n hn ∈ I)
    (π : ↑(I.erase (topCycleVertex n hn)) ≃ Fin (k - 1))
    (g : ↑(Iᶜ : Finset (Fin n)) ≃ Fin (n - k)) :
    labelVal (lsetZeroInvVerts hn hk hkn I π g) (topCycleVertex n hn) = n ∧
      (∀ (v : Fin n) (hv_top : v ≠ topCycleVertex n hn) (hvI : v ∈ I),
        labelVal (lsetZeroInvVerts hn hk hkn I π g) v =
          n - k + 1 + (π ⟨v, Finset.mem_erase.mpr ⟨hv_top, hvI⟩⟩).1) ∧
      (∀ (v : Fin n) (hvI : v ∉ I), labelVal (lsetZeroInvVerts hn hk hkn I π g) v =
        (g ⟨v, Finset.mem_compl.mpr hvI⟩).1 + 1) := by
  refine ⟨?_, fun v hv_top hvI ↦ ?_, fun v hvI ↦ ?_⟩
  · rw [labelVal_def]; change (lsetZeroInvVal hn hk hkn I π g (topCycleVertex n hn)).1 + 1 = n
    dsimp only [lsetZeroInvVal]; rw [dite_eq_left rfl]; dsimp; omega
  · rw [labelVal_def]; change (lsetZeroInvVal hn hk hkn I π g v).1 + 1 = _
    dsimp only [lsetZeroInvVal]; rw [dite_eq_right hv_top, dite_eq_left hvI]; dsimp; omega
  · have hv_top : v ≠ topCycleVertex n hn := fun h ↦ hvI (h ▸ hI_top)
    rw [labelVal_def]; change (lsetZeroInvVal hn hk hkn I π g v).1 + 1 = _
    dsimp only [lsetZeroInvVal]; rw [dite_eq_right hv_top, dite_eq_right hvI]

private lemma preimagePinnacleSet_lsetZeroInvVerts {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hkn : 2 * k ≤ n) (I : Finset (Fin n)) (hI_top : topCycleVertex n (by omega) ∈ I)
    (hI_ind : (SimpleGraph.cycleGraph n).IsIndepSet (I : Set (Fin n)))
    (π : ↑(I.erase (topCycleVertex n (by omega))) ≃ Fin (k - 1))
    (g : ↑(Iᶜ : Finset (Fin n)) ≃ Fin (n - k)) (hg : NoComplPinnacle I g) :
    preimagePinnacleSet (SimpleGraph.cycleGraph n)
      (lsetZeroInvVerts (by omega) hk (by omega) I π g) = I := by
  have hlab := labelVal_lsetZeroInvVerts (by omega) hk (by omega) I hI_top π g
  have hge_I : ∀ v ∈ I, n - k + 1 ≤ labelVal (lsetZeroInvVerts (by omega) hk (by omega) I π g) v :=
    fun v hv ↦ by by_cases hv_top : v = topCycleVertex n (by omega)
                  · subst hv_top; rw [hlab.1]; omega
                  · rw [hlab.2.1 v hv_top hv]; omega
  have hle_compl : ∀ v ∉ I, labelVal (lsetZeroInvVerts (by omega) hk (by omega) I π g) v ≤ n - k :=
    fun v hv ↦ by rw [hlab.2.2 v hv]; exact (g ⟨v, Finset.mem_compl.mpr hv⟩).isLt
  ext v; rw [mem_preimagePinnacleSet_iff]; refine ⟨fun hp ↦ by
    by_contra hv_not
    rcases hg ⟨v, Finset.mem_compl.mpr hv_not⟩ with ⟨w, hwI, hadj⟩ | ⟨⟨w, hw⟩, hadj, hlt⟩
    · have := hp.lt_of_adj hadj; have := hle_compl v hv_not; have := hge_I w hwI; omega
    · have h1 := hp.lt_of_adj hadj
      rw [hlab.2.2 v hv_not, hlab.2.2 w (Finset.mem_compl.mp hw)] at h1
      have hlt_val : (g ⟨v, Finset.mem_compl.mpr hv_not⟩).1 < (g ⟨w, hw⟩).1 := hlt; omega,
    fun hvI w hadj ↦ by
      have hw_not : w ∉ I := fun hwI ↦
        hI_ind (Finset.mem_coe.mpr hvI) (Finset.mem_coe.mpr hwI) hadj.ne hadj
      have := hle_compl w hw_not; have := hge_I v hvI; omega⟩

private lemma sigma_pinn_eq {α : Type*} {P : α → Prop} {A B : α → Type*} {a₁ a₂ : α}
    (h₁ : P a₁) (h₂ : P a₂) (ha : a₁ = a₂) (x₁ : A a₁) (x₂ : A a₂) (hx : HEq x₁ x₂)
    (y₁ : B a₁) (y₂ : B a₂) (hy : HEq y₁ y₂) :
    (⟨⟨a₁, h₁⟩, (x₁, y₁)⟩ : Σ a : {a // P a}, A a.1 × B a.1) = ⟨⟨a₂, h₂⟩, (x₂, y₂)⟩ := by
  subst ha; cases hx; cases hy; rfl

private lemma equiv_fin_heq {α : Type*} {S₁ S₂ : Finset α} {m : ℕ} (hS : S₁ = S₂)
    (e₁ : ↑S₁ ≃ Fin m) (e₂ : ↑S₂ ≃ Fin m) (he : ∀ x hx, e₁ ⟨x, hx⟩ = e₂ ⟨x, hS ▸ hx⟩) :
    HEq e₁ e₂ := by subst hS; apply heq_of_eq; ext ⟨x, hx⟩; exact congrArg Fin.val (he x hx)

private lemma noCompl_heq {n s : ℕ} {I₁ I₂ : Finset (Fin n)} (hI : I₁ = I₂)
    (g₁ : ↑(I₁ᶜ : Finset (Fin n)) ≃ Fin s) (hg₁ : NoComplPinnacle I₁ g₁)
    (g₂ : ↑(I₂ᶜ : Finset (Fin n)) ≃ Fin s) (hg₂ : NoComplPinnacle I₂ g₂)
    (hg : ∀ x hx, g₁ ⟨x, hx⟩ = g₂ ⟨x, hI ▸ hx⟩) :
    HEq (⟨g₁, hg₁⟩ : {g // NoComplPinnacle I₁ g}) (⟨g₂, hg₂⟩ : {g // NoComplPinnacle I₂ g}) := by
  subst hI; apply heq_of_eq; apply Subtype.ext; ext ⟨x, hx⟩; exact congrArg Fin.val (hg x hx)

private abbrev LsetZeroDom (n k : ℕ) (hn : 1 ≤ n) :=
  {lam : VertexLabeling (Fin n) //
    pinnacleSet (SimpleGraph.cycleGraph n) lam = topPinnacleSet n k ∧
      labelVal lam (topCycleVertex n hn) = n}

private abbrev LsetZeroCodom (n k : ℕ) (hn : 1 ≤ n) :=
  Σ I : {I : Finset (Fin n) // I.card = k ∧ topCycleVertex n hn ∈ I ∧
        (SimpleGraph.cycleGraph n).IsIndepSet (I : Set (Fin n))},
    (↑(I.1.erase (topCycleVertex n hn)) ≃ Fin (k - 1)) ×
      {g : ↑((I.1)ᶜ : Finset (Fin n)) ≃ Fin (n - k) // NoComplPinnacle I.1 g}

private noncomputable def lsetZeroToFun {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    LsetZeroDom n k (by omega) → LsetZeroCodom n k (by omega) := fun ⟨lam, hpin, htop⟩ ↦ by
  classical
  let topV := topCycleVertex n (by omega)
  let I := preimagePinnacleSet (SimpleGraph.cycleGraph n) lam
  have hI_card : I.card = k := by
    rw [← pinnacleSet_card_eq_preimage_card, hpin, card_topPinnacleSet (by omega)]
  have hI_top : topV ∈ I := by
    rw [mem_preimagePinnacleSet_iff_mem_pinnacleSet, hpin, htop, mem_topPinnacleSet_iff]; omega
  have hI_ind := isIndepSet_preimagePinnacleSet (SimpleGraph.cycleGraph n) lam
  have hI_mem_top : ∀ v : Fin n, v ∈ I ↔ n - k + 1 ≤ labelVal lam v := fun v ↦ by
    rw [mem_preimagePinnacleSet_iff_mem_pinnacleSet, hpin, mem_topPinnacleSet_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa using labelVal_le lam v⟩⟩
  let toFinK1 : ↑(I.erase topV) → Fin (k - 1) := fun x ↦
    have hge := (hI_mem_top x.1).mp (Finset.mem_erase.mp x.2).2
    have hlt : labelVal lam x.1 < n := by
      have hle' : labelVal lam x.1 ≤ n := by simpa using labelVal_le lam x.1
      have hne : labelVal lam x.1 ≠ n := fun h ↦
        (Finset.mem_erase.mp x.2).1 (labelVal_injective lam (h.trans htop.symm))
      omega
    ⟨labelVal lam x.1 - (n - k + 1), by omega⟩
  let π : ↑(I.erase topV) ≃ Fin (k - 1) := Equiv.ofBijective toFinK1
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u v h ↦ by
      have := (hI_mem_top u.1).mp (Finset.mem_erase.mp u.2).2
      have := (hI_mem_top v.1).mp (Finset.mem_erase.mp v.2).2
      have hval := congrArg Fin.val h; dsimp only [toFinK1] at hval
      exact Subtype.ext (labelVal_injective lam (by omega)),
      by rw [Fintype.card_coe, Finset.card_erase_of_mem hI_top, hI_card, Fintype.card_fin]⟩)
  let toNK : ↑(Iᶜ : Finset (Fin n)) → Fin (n - k) := fun x ↦
    have hpos := labelVal_pos lam x.1
    have hlt : labelVal lam x.1 < n - k + 1 := by
      by_contra hge; exact (Finset.mem_compl.mp x.2) ((hI_mem_top x.1).mpr (by omega))
    ⟨labelVal lam x.1 - 1, by omega⟩
  let g : ↑(Iᶜ : Finset (Fin n)) ≃ Fin (n - k) := Equiv.ofBijective toNK
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u v h ↦ by
      have := labelVal_pos lam u.1; have := labelVal_pos lam v.1
      have hval := congrArg Fin.val h; dsimp only [toNK] at hval
      exact Subtype.ext (labelVal_injective lam (by omega)),
      by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hI_card, Fintype.card_fin]⟩)
  have hg_no : NoComplPinnacle I g := fun x ↦ by
    have hnot_pin : ¬ IsPinnacle (SimpleGraph.cycleGraph n) lam x.1 := fun hp ↦
      Finset.mem_compl.mp x.2 (mem_preimagePinnacleSet_iff.mpr hp)
    rw [isPinnacle_def] at hnot_pin; push Not at hnot_pin
    rcases hnot_pin with ⟨w, hadj, hle⟩
    have hlt := lt_of_le_of_ne hle (fun h ↦ hadj.ne (labelVal_injective lam h))
    by_cases hwI : w ∈ I
    · exact Or.inl ⟨w, hwI, hadj⟩
    · refine Or.inr ⟨⟨w, Finset.mem_compl.mpr hwI⟩, hadj, ?_⟩
      rw [Fin.lt_def]; change (toNK x).1 < (toNK ⟨w, Finset.mem_compl.mpr hwI⟩).1
      dsimp only [toNK]; have := labelVal_pos lam x.1; have := labelVal_pos lam w; omega
  exact ⟨⟨I, hI_card, hI_top, hI_ind⟩, π, ⟨g, hg_no⟩⟩

private noncomputable def lsetZeroInvFun {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    LsetZeroCodom n k (by omega) → LsetZeroDom n k (by omega) :=
  fun ⟨⟨I, hI_card, hI_top, hI_ind⟩, π, ⟨g, hg_no⟩⟩ ↦
    let topV := topCycleVertex n (by omega)
    let lam := lsetZeroInvVerts (by omega) hk (by omega) I π g
    have hlab := labelVal_lsetZeroInvVerts (by omega) hk (by omega) I hI_top π g
    have hpre := preimagePinnacleSet_lsetZeroInvVerts hn hk hkn I hI_top hI_ind π g hg_no
    have hpin : pinnacleSet (SimpleGraph.cycleGraph n) lam = topPinnacleSet n k := by
      rw [pinnacleSet_def, hpre]; refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        refine mem_topPinnacleSet_iff.mpr ⟨?_, by simpa using labelVal_le lam v⟩
        by_cases hv_top : v = topV
        · subst hv_top; rw [hlab.1]; omega
        · rw [hlab.2.1 v hv_top hv]; omega
      · rw [Finset.card_image_of_injective _ (labelVal_injective lam), hI_card,
          card_topPinnacleSet (by omega)]
    ⟨lam, hpin, hlab.1⟩

private noncomputable def lsetZeroEquivVerts {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    LsetZeroDom n k (by omega) ≃ LsetZeroCodom n k (by omega) :=
  let topV := topCycleVertex n (by omega)
  { toFun := lsetZeroToFun hn hk hkn
    invFun := lsetZeroInvFun hn hk hkn
    left_inv := fun ⟨lam, hpin, htop⟩ ↦ by
      apply Subtype.ext; apply vertexLabeling_ext; intro w; dsimp only [lsetZeroInvFun]
      let I := preimagePinnacleSet (SimpleGraph.cycleGraph n) lam
      have hI_top : topV ∈ I := by
        rw [mem_preimagePinnacleSet_iff_mem_pinnacleSet, hpin, htop, mem_topPinnacleSet_iff]; omega
      let res := lsetZeroToFun hn hk hkn ⟨lam, hpin, htop⟩
      have hlab := labelVal_lsetZeroInvVerts (by omega) hk (by omega) I hI_top res.2.1 res.2.2.1
      by_cases hw_top : w = topV
      · subst hw_top; exact hlab.1.trans htop.symm
      · by_cases hwI : w ∈ I
        · have hw_ge : n - k + 1 ≤ labelVal lam w := by
            rw [mem_preimagePinnacleSet_iff_mem_pinnacleSet, hpin, mem_topPinnacleSet_iff] at hwI
            exact hwI.1
          change labelVal (lsetZeroInvVerts (by omega) hk (by omega) I res.2.1 res.2.2.1) w = _
          rw [hlab.2.1 w hw_top hwI]; dsimp only [res, lsetZeroToFun]
          change n - k + 1 + (labelVal lam w - (n - k + 1)) = _; omega
        · have := labelVal_pos lam w
          change labelVal (lsetZeroInvVerts (by omega) hk (by omega) I res.2.1 res.2.2.1) w = _
          rw [hlab.2.2 w hwI]; dsimp only [res, lsetZeroToFun]
          change (labelVal lam w - 1) + 1 = _; omega
    right_inv := fun ⟨⟨I, hI_card, hI_top, hI_ind⟩, π, ⟨g, hg_no⟩⟩ ↦ by
      let lam := lsetZeroInvVerts (by omega) hk (by omega) I π g
      have hlab := labelVal_lsetZeroInvVerts (by omega) hk (by omega) I hI_top π g
      have hpre := preimagePinnacleSet_lsetZeroInvVerts hn hk hkn I hI_top hI_ind π g hg_no
      dsimp only [lsetZeroToFun, lsetZeroInvFun]
      refine sigma_pinn_eq (A := fun S ↦ ↑(S.erase topV) ≃ Fin (k - 1))
        (B := fun S ↦ {g : ↑(Sᶜ : Finset (Fin n)) ≃ Fin (n - k) // NoComplPinnacle S g})
        _ ⟨hI_card, hI_top, hI_ind⟩ hpre _ π ?_ _ ⟨g, hg_no⟩ ?_
      · refine equiv_fin_heq (by rw [hpre]) _ _ fun x hx ↦ Fin.ext ?_
        have hx' : x ∈ I.erase topV := hpre ▸ hx
        change labelVal lam x - (n - k + 1) = (π ⟨x, hx'⟩).1
        rw [hlab.2.1 x (Finset.mem_erase.mp hx').1 (Finset.mem_erase.mp hx').2]; omega
      · refine noCompl_heq hpre _ _ _ _ fun x hx ↦ Fin.ext ?_
        have hx' : x ∈ (Iᶜ : Finset (Fin n)) := hpre ▸ hx
        change labelVal lam x - 1 = (g ⟨x, hx'⟩).1
        rw [hlab.2.2 x (Finset.mem_compl.mp hx')]; omega }

private lemma take_sum_succ (K : List ℕ) {m : ℕ} (hm : m < K.length) :
    (K.take (m + 1)).sum = (K.take m).sum + K.getD m 0 := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hm,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; simp

private lemma take_sum_mono (K : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (K.take a).sum ≤ (K.take b).sum := by
  rw [show b = a + (b - a) from by omega, List.take_add, List.sum_append]; omega

private def compGapStart (K : List ℕ) (j : ℕ) : ℕ := (K.take j).sum + j

private def compPrefixPos (K : List ℕ) (j : ℕ) : ℕ := (K.take (j + 1)).sum + j

private lemma getD_pos_of_mem_posComp {n k : ℕ} {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) {j : ℕ} (hj : j < k) :
    1 ≤ K.getD j 0 := by
  rcases Combinatorics.mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, hpos, _⟩
  have hj_lt : j < K.length := hlen.symm ▸ hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; exact hpos _ (List.getElem_mem _)

private lemma compPrefixPos_eq_compGapStart_add (K : List ℕ) {j k : ℕ} (hj : j < k)
    (hlen : K.length = k) : compPrefixPos K j = compGapStart K j + K.getD j 0 := by
  dsimp only [compPrefixPos, compGapStart]; rw [take_sum_succ K (hlen.symm ▸ hj)]; omega

private lemma compPrefixPos_last {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) :
    compPrefixPos K (k - 1) = n - 1 := by
  rcases Combinatorics.mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, _, hsum⟩
  dsimp only [compPrefixPos]; rw [show k - 1 + 1 = k from by omega, ← hlen, List.take_length, hsum]
  omega

private lemma compPrefixPos_pos {n k : ℕ} {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) {j : ℕ} (hj : j < k) :
    1 ≤ compPrefixPos K j := by
  have hj_lt := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1.symm ▸ hj
  have := getD_pos_of_mem_posComp hK hj
  dsimp only [compPrefixPos]; rw [take_sum_succ K hj_lt]; omega

private lemma compPrefixPos_step {n k : ℕ} {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) {i j : ℕ} (hij : i < j)
    (hj : j < k) : compPrefixPos K i + 2 ≤ compPrefixPos K j := by
  have hj_lt := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1.symm ▸ hj
  have := getD_pos_of_mem_posComp hK hj; have := take_sum_mono K (show i + 1 ≤ j from hij)
  dsimp only [compPrefixPos]; rw [take_sum_succ K hj_lt]; omega

private lemma compPrefixPos_lt_n {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) {j : ℕ} (hj : j < k) :
    compPrefixPos K j < n := by
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
  · rw [compPrefixPos_last hk hkn hK]; omega
  · have := compPrefixPos_step hK hlt (by omega); rw [compPrefixPos_last hk hkn hK] at this; omega

private def pinnVertsOfComp {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin k ↦ ⟨compPrefixPos K j.1, compPrefixPos_lt_n hk hkn hK j.isLt⟩

private lemma pinnVertsOfComp_props {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) :
    let I := pinnVertsOfComp hk hkn hK
    I.card = k ∧ topCycleVertex n (by omega) ∈ I ∧
      (SimpleGraph.cycleGraph n).IsIndepSet (I : Set (Fin n)) := by
  let f : Fin k → Fin n := fun j ↦ ⟨compPrefixPos K j.1, compPrefixPos_lt_n hk hkn hK j.isLt⟩
  have hf_mono : StrictMono f := fun a b hab ↦
    Fin.mk_lt_mk.mpr (by have := compPrefixPos_step hK hab b.isLt; omega)
  have hno_adj : ∀ {i j : Fin k}, i < j → ¬ (SimpleGraph.cycleGraph n).Adj (f i) (f j) :=
    fun {i j} hij hadj ↦ by
      have := compPrefixPos_step hK hij j.isLt; have := compPrefixPos_pos hK i.isLt
      have := compPrefixPos_lt_n hk hkn hK j.isLt; rw [SimpleGraph.cycleGraph_adj'] at hadj
      rcases hadj with h1 | h1
      · rw [Fin.coe_sub_iff_lt.mpr (hf_mono hij)] at h1; dsimp [f] at h1; omega
      · rw [Fin.coe_sub_iff_le.mpr (hf_mono.monotone (le_of_lt hij))] at h1; dsimp [f] at h1; omega
  refine ⟨by dsimp only [pinnVertsOfComp]; rw [Finset.card_image_of_injective _ hf_mono.injective,
    Finset.card_univ, Fintype.card_fin], Finset.mem_image.mpr ⟨⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩,
    Finset.mem_univ _, Fin.ext (compPrefixPos_last hk hkn hK)⟩, fun u hu v hv huv hadj ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hno_adj hij hadj
    · exact huv rfl
    · exact hno_adj hij hadj.symm⟩

private def compOfPinnVerts {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k) : List ℕ :=
  let e := I.orderEmbOfFin hI
  List.ofFn fun j : Fin k ↦
    if hj : j.1 = 0 then (e j).1 else (e j).1 - (e ⟨j.1 - 1, by omega⟩).1 - 1

private lemma getD_compOfPinnVerts {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k)
    (m : ℕ) (hm : m < k) : (compOfPinnVerts I hI).getD m 0 =
      if hm0 : m = 0 then (I.orderEmbOfFin hI ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩).1
      else (I.orderEmbOfFin hI ⟨m, hm⟩).1 - (I.orderEmbOfFin hI ⟨m - 1, by omega⟩).1 - 1 := by
  dsimp only [compOfPinnVerts]; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hm]
  split_ifs with hm0
  · subst hm0; simp
  · simp

private lemma compOfPinnVerts_take_sum {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k) :
    ∀ (m : ℕ) (hm : m ≤ k) (hm1 : 1 ≤ m),
      ((compOfPinnVerts I hI).take m).sum + m = (I.orderEmbOfFin hI ⟨m - 1, by omega⟩).1 + 1 := by
  intro m; induction m with
  | zero => intro _ hm0; omega
  | succ m ih =>
    intro hm _; have hm_len : m < (compOfPinnVerts I hI).length := by simp [compOfPinnVerts]; omega
    rw [take_sum_succ _ hm_len, getD_compOfPinnVerts I hI m hm]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have ih' := ih (Nat.le_of_succ_le hm) (Nat.pos_of_ne_zero hm0)
      have hlt : (I.orderEmbOfFin hI ⟨m - 1, by omega⟩).1 < (I.orderEmbOfFin hI ⟨m, hm⟩).1 :=
        (I.orderEmbOfFin hI).strictMono (Fin.mk_lt_mk.mpr (by omega))
      rw [dite_eq_right hm0]; dsimp; omega

private lemma compOfPinnVerts_mem {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {I : Finset (Fin n)} (hI : I.card = k) (htop : topCycleVertex n (by omega) ∈ I)
    (hindep : (SimpleGraph.cycleGraph n).IsIndepSet (I : Set (Fin n))) :
    compOfPinnVerts I hI ∈ Combinatorics.posCompositionsOfLength k (n - k) := by
  have : NeZero n := ⟨by omega⟩; let e := I.orderEmbOfFin hI
  have he_last : e ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = topCycleVertex n (by omega) := by
    rw [Finset.orderEmbOfFin_last hI hk]
    exact le_antisymm (Fin.le_def.mpr (Nat.le_sub_one_of_lt
      (I.max' (Finset.card_pos.mp (hI.symm ▸ hk))).isLt)) (I.le_max' _ htop)
  have h1 : ∀ j : Fin k, 1 ≤ (if hj : j.1 = 0 then (e j).1
      else (e j).1 - (e ⟨j.1 - 1, by omega⟩).1 - 1) := fun j ↦ by
    split_ifs with hj
    · by_contra h0
      have h0_mem : (0 : Fin n) ∈ I :=
        (Fin.ext (by simp only [Fin.val_zero]; omega) : e j = 0) ▸ Finset.orderEmbOfFin_mem I hI j
      have hadj : (SimpleGraph.cycleGraph n).Adj (topCycleVertex n (by omega)) 0 := by
        rw [SimpleGraph.cycleGraph_adj']; right
        rw [Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def]; simp [topCycleVertex]; omega)]
        simp [topCycleVertex]; omega
      exact hindep htop h0_mem (fun h ↦ by
        have := congrArg Fin.val h; simp [topCycleVertex] at this; omega) hadj
    · let prev : Fin k := ⟨j.1 - 1, by omega⟩
      have hlt : e prev < e j := e.strictMono (Fin.mk_lt_mk.mpr (by omega)); by_contra h0
      have hadj : (SimpleGraph.cycleGraph n).Adj (e prev) (e j) := by
        rw [SimpleGraph.cycleGraph_adj']; right; rw [Fin.coe_sub_iff_le.mpr (le_of_lt hlt)]
        dsimp only [prev] at *; omega
      exact hindep (Finset.orderEmbOfFin_mem I hI prev)
        (Finset.orderEmbOfFin_mem I hI j) hlt.ne hadj
  have hsum_k : (compOfPinnVerts I hI).sum = n - k := by
    have hp := compOfPinnVerts_take_sum I hI k le_rfl hk
    have hlen : (compOfPinnVerts I hI).length = k := by simp [compOfPinnVerts]
    nth_rw 1 [← hlen] at hp; rw [List.take_length, congrArg Fin.val he_last] at hp
    change _ + k = n - 1 + 1 at hp; omega
  exact Combinatorics.mem_posCompositionsOfLength_iff.mpr ⟨by simp [compOfPinnVerts],
    fun x hx ↦ by rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; exact h1 j, hsum_k⟩

private lemma pinnVertsOfComp_compOfPinnVerts {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {I : Finset (Fin n)} (hI : I.card = k) (htop : topCycleVertex n (by omega) ∈ I)
    (hindep : (SimpleGraph.cycleGraph n).IsIndepSet (I : Set (Fin n))) :
    pinnVertsOfComp hk hkn (compOfPinnVerts_mem hn hk hkn hI htop hindep) = I := by
  dsimp only [pinnVertsOfComp]; conv_rhs => rw [← Finset.image_orderEmbOfFin_univ I hI]
  congr 1; funext j; apply Fin.ext
  have hp := compOfPinnVerts_take_sum I hI (j.1 + 1) j.isLt (Nat.succ_pos _)
  rw [congrArg (I.orderEmbOfFin hI) (Fin.ext (by simp) :
    (⟨j.1 + 1 - 1, by omega⟩ : Fin k) = j)] at hp
  dsimp only [compPrefixPos]; omega

private lemma compOfPinnVerts_pinnVertsOfComp {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) :
    compOfPinnVerts (pinnVertsOfComp hk hkn hK) (pinnVertsOfComp_props hn hk hkn hK).1 = K := by
  let I := pinnVertsOfComp hk hkn hK; have hI_card := (pinnVertsOfComp_props hn hk hkn hK).1
  let f : Fin k → Fin n := fun j ↦ ⟨compPrefixPos K j.1, compPrefixPos_lt_n hk hkn hK j.isLt⟩
  have hf_eq : f = I.orderEmbOfFin hI_card := Finset.orderEmbOfFin_unique hI_card
    (fun j ↦ Finset.mem_image_of_mem f (Finset.mem_univ j))
    (fun a b hab ↦ Fin.mk_lt_mk.mpr (by have := compPrefixPos_step hK hab b.isLt; omega))
  have hlen : K.length = k := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1
  refine List.ext_getElem (by simp [compOfPinnVerts, hlen]) fun m hm1 hm2 ↦ ?_
  have hget1 : (compOfPinnVerts I hI_card).getD m 0 = (compOfPinnVerts I hI_card)[m] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1]; rfl
  have hget2 : K.getD m 0 = K[m] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm2]; rfl
  rw [← hget1, ← hget2, getD_compOfPinnVerts I hI_card m (hlen ▸ hm2), ← hf_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [dite_eq_left rfl]; dsimp [f, compPrefixPos]; rw [take_sum_succ K hm2]; simp
  · rw [dite_eq_right (Nat.ne_of_gt hm_pos)]; dsimp [f, compPrefixPos]
    rw [take_sum_succ K hm2, show m - 1 + 1 = m from by omega]; omega

private noncomputable def validPinnVertsEquiv {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    {I : Finset (Fin n) //
        I.card = k ∧ topCycleVertex n (by omega) ∈ I ∧
          (SimpleGraph.cycleGraph n).IsIndepSet (I : Set (Fin n))} ≃
      {K : List ℕ // K ∈ Combinatorics.posCompositionsOfLength k (n - k)} where
  toFun I := ⟨compOfPinnVerts I.1 I.2.1, compOfPinnVerts_mem hn hk hkn I.2.1 I.2.2.1 I.2.2.2⟩
  invFun K := ⟨pinnVertsOfComp hk hkn K.2, pinnVertsOfComp_props hn hk hkn K.2⟩
  left_inv I := Subtype.ext (pinnVertsOfComp_compOfPinnVerts hn hk hkn I.2.1 I.2.2.1 I.2.2.2)
  right_inv K := Subtype.ext (compOfPinnVerts_pinnVertsOfComp hn hk hkn K.2)

private lemma gapVertex_lt_n {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) (j : Fin k)
    (t : Fin (K.getD j.1 0)) : compGapStart K j.1 + t.1 < n := by
  have h1 : compGapStart K j.1 + t.1 < compPrefixPos K j.1 := by
    rw [compPrefixPos_eq_compGapStart_add K j.isLt
      (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1]
    exact Nat.add_lt_add_left t.isLt _
  exact lt_trans h1 (compPrefixPos_lt_n hk hkn hK j.isLt)

private lemma gapVertex_notMem {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) (j : Fin k)
    (t : Fin (K.getD j.1 0)) :
    (⟨compGapStart K j.1 + t.1, gapVertex_lt_n hk hkn hK j t⟩ : Fin n) ∉
      pinnVertsOfComp hk hkn hK := by
  have hlen : K.length = k := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1
  intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  have hval := congrArg Fin.val hi; dsimp at hval
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have := take_sum_mono K (Nat.lt_iff_add_one_le.mp hij)
    dsimp [compPrefixPos, compGapStart] at hval; omega
  · rw [compPrefixPos_eq_compGapStart_add K i.isLt hlen] at hval
    dsimp only [compGapStart] at hval; rw [hij] at hval; have := t.isLt; omega
  · have := compPrefixPos_step hK hij i.isLt
    rw [compPrefixPos_eq_compGapStart_add K j.isLt hlen] at this; have := t.isLt; omega

private noncomputable def gapEquiv {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) :
    (Σ j : Fin k, Fin (K.getD j.1 0)) ≃ ↑((pinnVertsOfComp hk hkn hK)ᶜ : Finset (Fin n)) :=
  let I := pinnVertsOfComp hk hkn hK
  let f : (Σ j : Fin k, Fin (K.getD j.1 0)) → ↑(Iᶜ : Finset (Fin n)) := fun p ↦
    ⟨⟨compGapStart K p.1.1 + p.2.1, gapVertex_lt_n hk hkn hK p.1 p.2⟩,
      Finset.mem_compl.mpr (gapVertex_notMem hk hkn hK p.1 p.2)⟩
  have hfinj : Function.Injective f := by
    have hlen : K.length = k := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1
    have hlt_blk : ∀ {j₁ j₂ : Fin k} (t₁ : Fin (K.getD j₁.1 0)) (t₂ : Fin (K.getD j₂.1 0)),
        j₁.1 < j₂.1 → f ⟨j₁, t₁⟩ ≠ f ⟨j₂, t₂⟩ := fun {j₁ j₂} t₁ t₂ hlt heq ↦ by
      have hval := congrArg (fun x : ↑(Iᶜ : Finset (Fin n)) ↦ x.1.1) heq; dsimp [f] at hval
      have hmono := take_sum_mono K (Nat.lt_iff_add_one_le.mp hlt)
      have ht1_lt : compGapStart K j₁.1 + t₁.1 < compPrefixPos K j₁.1 := by
        rw [compPrefixPos_eq_compGapStart_add K j₁.isLt hlen]; exact Nat.add_lt_add_left t₁.isLt _
      dsimp [compPrefixPos, compGapStart] at hmono ht1_lt hval; omega
    rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
    rcases lt_trichotomy j₁.1 j₂.1 with hj | hj | hj
    · exact absurd h (hlt_blk t₁ t₂ hj)
    · have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
      have hval := congrArg (fun x : ↑(Iᶜ : Finset (Fin n)) ↦ x.1.1) h; dsimp [f] at hval
      have : t₁ = t₂ := Fin.ext (by omega); subst this; rfl
    · exact absurd h.symm (hlt_blk t₂ t₁ hj)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
    rw [Fintype.card_sigma, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
      (pinnVertsOfComp_props hn hk hkn hK).1]
    rcases Combinatorics.mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, _, hsum⟩
    simp only [Fintype.card_fin]
    have h1 : ∀ (m : ℕ) (hm : m ≤ k), ∑ i : Fin m, K.getD i.1 0 = (K.take m).sum := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]
        rw [ih (Nat.le_of_succ_le hm), take_sum_succ K (hlen.symm ▸ hm)]; rfl
    rw [h1 k le_rfl]; nth_rw 1 [← hlen]; rw [List.take_length, hsum]⟩)

private lemma gapEquiv_apply_val {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k))
    (j : Fin k) (t : Fin (K.getD j.1 0)) :
    ((gapEquiv hn hk hkn hK ⟨j, t⟩).1).1 = compGapStart K j.1 + t.1 := rfl

private lemma gapEquiv_adj_left_mem {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k))
    (j : Fin k) (t : Fin (K.getD j.1 0)) (ht0 : t.1 = 0) :
    ∃ w ∈ pinnVertsOfComp hk hkn hK,
      (SimpleGraph.cycleGraph n).Adj (gapEquiv hn hk hkn hK ⟨j, t⟩).1 w := by
  have : NeZero n := ⟨by omega⟩; let v := (gapEquiv hn hk hkn hK ⟨j, t⟩).1
  by_cases hj0 : j.1 = 0
  · refine ⟨topCycleVertex n (by omega), (pinnVertsOfComp_props hn hk hkn hK).2.1, ?_⟩
    have hv0 : v = 0 := Fin.ext (by
      change ((gapEquiv hn hk hkn hK ⟨j, t⟩).1).1 = 0
      rw [gapEquiv_apply_val, ht0, hj0]; simp [compGapStart])
    change (SimpleGraph.cycleGraph n).Adj v (topCycleVertex n (by omega))
    rw [hv0, SimpleGraph.cycleGraph_adj']; left
    rw [Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def]; simp [topCycleVertex]; omega)]
    simp [topCycleVertex]; omega
  · let prev : Fin k := ⟨j.1 - 1, by omega⟩
    let w : Fin n := ⟨compPrefixPos K prev.1, compPrefixPos_lt_n hk hkn hK prev.isLt⟩
    refine ⟨w, Finset.mem_image_of_mem _ (Finset.mem_univ prev), ?_⟩
    have hgap : compGapStart K j.1 + t.1 = compPrefixPos K prev.1 + 1 := by
      rw [ht0]; dsimp [compGapStart, compPrefixPos, prev]
      rw [show j.1 - 1 + 1 = j.1 from by omega]; omega
    have hw_lt : w < (gapEquiv hn hk hkn hK ⟨j, t⟩).1 :=
      Fin.lt_def.mpr (by rw [gapEquiv_apply_val, hgap]; dsimp [w]; omega)
    rw [SimpleGraph.cycleGraph_adj']; left
    rw [Fin.coe_sub_iff_le.mpr (le_of_lt hw_lt), gapEquiv_apply_val, hgap]
    change compPrefixPos K prev.1 + 1 - compPrefixPos K prev.1 = 1; omega

private lemma gapEquiv_adj_right_mem {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k))
    (j : Fin k) (t : Fin (K.getD j.1 0)) (ht_last : t.1 + 1 = K.getD j.1 0) :
    ∃ w ∈ pinnVertsOfComp hk hkn hK,
      (SimpleGraph.cycleGraph n).Adj (gapEquiv hn hk hkn hK ⟨j, t⟩).1 w := by
  have hlen : K.length = k := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1
  let w : Fin n := ⟨compPrefixPos K j.1, compPrefixPos_lt_n hk hkn hK j.isLt⟩
  refine ⟨w, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
  have hw_eq := compPrefixPos_eq_compGapStart_add K j.isLt hlen
  have hv_lt : (gapEquiv hn hk hkn hK ⟨j, t⟩).1 < w :=
    Fin.lt_def.mpr (by rw [gapEquiv_apply_val]; dsimp [w]; omega)
  rw [SimpleGraph.cycleGraph_adj']; right
  rw [Fin.coe_sub_iff_le.mpr (le_of_lt hv_lt), gapEquiv_apply_val]
  change compPrefixPos K j.1 - (compGapStart K j.1 + t.1) = 1; omega

private lemma gapEquiv_interior_adj {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k))
    (j : Fin k) (t : Fin (K.getD j.1 0)) (ht0 : 0 < t.1) (ht1 : t.1 + 1 < K.getD j.1 0) :
    (SimpleGraph.cycleGraph n).Adj (gapEquiv hn hk hkn hK ⟨j, t⟩).1
        (gapEquiv hn hk hkn hK ⟨j, ⟨t.1 - 1, by omega⟩⟩).1 ∧
      (SimpleGraph.cycleGraph n).Adj (gapEquiv hn hk hkn hK ⟨j, t⟩).1
        (gapEquiv hn hk hkn hK ⟨j, ⟨t.1 + 1, ht1⟩⟩).1 ∧
      ∀ w : Fin n, (SimpleGraph.cycleGraph n).Adj (gapEquiv hn hk hkn hK ⟨j, t⟩).1 w →
        w = (gapEquiv hn hk hkn hK ⟨j, ⟨t.1 - 1, by omega⟩⟩).1 ∨
          w = (gapEquiv hn hk hkn hK ⟨j, ⟨t.1 + 1, ht1⟩⟩).1 := by
  let v := (gapEquiv hn hk hkn hK ⟨j, t⟩).1
  let vL := (gapEquiv hn hk hkn hK ⟨j, ⟨t.1 - 1, by omega⟩⟩).1
  let vR := (gapEquiv hn hk hkn hK ⟨j, ⟨t.1 + 1, ht1⟩⟩).1
  have hvL : vL.1 = compGapStart K j.1 + (t.1 - 1) := gapEquiv_apply_val _ _ _ _ _ _
  have hv : v.1 = compGapStart K j.1 + t.1 := gapEquiv_apply_val _ _ _ _ _ _
  have hvR : vR.1 = compGapStart K j.1 + (t.1 + 1) := gapEquiv_apply_val _ _ _ _ _ _
  have hadjL : (SimpleGraph.cycleGraph n).Adj v vL := by
    rw [SimpleGraph.cycleGraph_adj']; left
    rw [Fin.coe_sub_iff_le.mpr (le_of_lt (Fin.mk_lt_mk.mpr (by rw [hvL, hv]; omega))), hvL, hv]
    omega
  have hadjR : (SimpleGraph.cycleGraph n).Adj v vR := by
    rw [SimpleGraph.cycleGraph_adj']; right
    rw [Fin.coe_sub_iff_le.mpr (le_of_lt (Fin.mk_lt_mk.mpr (by rw [hv, hvR]; omega))), hv, hvR]
    omega
  refine ⟨hadjL, hadjR, fun w hw ↦ ?_⟩
  have : NeZero n := ⟨by omega⟩
  have hLR : vL ≠ vR := fun heq ↦ by have := congrArg Fin.val heq; rw [hvL, hvR] at this; omega
  rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj hw hadjL hadjR with h | h | h
  · exact Or.inl h
  · exact absurd h hLR
  · exact Or.inr h.symm

/-- Predicate asserting that a permutation `σ` of `Fin m` has no interior local maximum (peak). -/
def NoInteriorPeak {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ t : Fin m, 0 < t.1 → ∀ ht1 : t.1 + 1 < m,
    σ t < σ ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ∨ σ t < σ ⟨t.1 + 1, ht1⟩

theorem noInteriorPeak_def {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    NoInteriorPeak σ ↔
      ∀ t : Fin m, 0 < t.1 → ∀ ht1 : t.1 + 1 < m,
        σ t < σ ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ∨ σ t < σ ⟨t.1 + 1, ht1⟩ :=
  Iff.rfl

private instance decidableNoInteriorPeak {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Decidable (NoInteriorPeak σ) :=
  inferInstanceAs (Decidable (∀ t : Fin m, 0 < t.1 → ∀ ht1 : t.1 + 1 < m,
    σ t < σ ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ∨ σ t < σ ⟨t.1 + 1, ht1⟩))

/-- Predicate asserting that a bijection from `Σ j, Fin (a j)` to `Fin s` induces no interior
local maximum in any gap block `j`. -/
def NoGapInteriorPeak {k : ℕ} (a : Fin k → ℕ) (s : ℕ)
    (f : (Σ j : Fin k, Fin (a j)) ≃ Fin s) : Prop :=
  ∀ (j : Fin k) (t : Fin (a j)), 0 < t.1 → ∀ ht1 : t.1 + 1 < a j,
    f ⟨j, t⟩ < f ⟨j, ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩⟩ ∨
      f ⟨j, t⟩ < f ⟨j, ⟨t.1 + 1, ht1⟩⟩

theorem noGapInteriorPeak_def {k : ℕ} (a : Fin k → ℕ) (s : ℕ)
    (f : (Σ j : Fin k, Fin (a j)) ≃ Fin s) :
    NoGapInteriorPeak a s f ↔
      ∀ (j : Fin k) (t : Fin (a j)), 0 < t.1 → ∀ ht1 : t.1 + 1 < a j,
        f ⟨j, t⟩ < f ⟨j, ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩⟩ ∨
          f ⟨j, t⟩ < f ⟨j, ⟨t.1 + 1, ht1⟩⟩ :=
  Iff.rfl

private noncomputable def gapPeakEquiv {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositionsOfLength k (n - k)) :
    {g : ↑((pinnVertsOfComp hk hkn hK)ᶜ : Finset (Fin n)) ≃ Fin (n - k) //
        NoComplPinnacle (pinnVertsOfComp hk hkn hK) g} ≃
      {f : (Σ j : Fin k, Fin (K.getD j.1 0)) ≃ Fin (n - k) //
        NoGapInteriorPeak (fun j : Fin k ↦ K.getD j.1 0) (n - k) f} :=
  let eGap := gapEquiv hn hk hkn hK
  { toFun := fun ⟨g, hg⟩ ↦ ⟨eGap.trans g, fun j t ht0 ht1 ↦ by
      have hadj := gapEquiv_interior_adj hn hk hkn hK j t ht0 ht1
      rcases hg (eGap ⟨j, t⟩) with ⟨w, hwI, hvw⟩ | ⟨w, hvw, hlt⟩
      · exfalso; rcases hadj.2.2 w hvw with rfl | rfl
        · exact (Finset.mem_compl.mp (eGap ⟨j, ⟨t.1 - 1, _⟩⟩).2) hwI
        · exact (Finset.mem_compl.mp (eGap ⟨j, ⟨t.1 + 1, ht1⟩⟩).2) hwI
      · rcases hadj.2.2 w.1 hvw with hwL | hwR
        · left; have hw_eq : w = eGap ⟨j, ⟨t.1 - 1, _⟩⟩ := Subtype.ext hwL; subst hw_eq; exact hlt
        · right; have hw_eq : w = eGap ⟨j, ⟨t.1 + 1, ht1⟩⟩ := Subtype.ext hwR
          subst hw_eq; exact hlt⟩
    invFun := fun ⟨f, hf⟩ ↦ ⟨eGap.symm.trans f, fun v ↦ by
      rcases hvp : eGap.symm v with ⟨j, t⟩
      have hv_eq : v = eGap ⟨j, t⟩ := by rw [← hvp, eGap.apply_symm_apply]
      subst hv_eq
      by_cases ht0 : t.1 = 0
      · exact Or.inl (gapEquiv_adj_left_mem hn hk hkn hK j t ht0)
      · by_cases ht1 : t.1 + 1 = K.getD j.1 0
        · exact Or.inl (gapEquiv_adj_right_mem hn hk hkn hK j t ht1)
        · have ht_pos : 0 < t.1 := Nat.pos_of_ne_zero ht0
          have ht_lt : t.1 + 1 < K.getD j.1 0 := lt_of_le_of_ne t.isLt ht1
          have hadj := gapEquiv_interior_adj hn hk hkn hK j t ht_pos ht_lt
          rcases hf j t ht_pos ht_lt with hL | hR
          · refine Or.inr ⟨eGap ⟨j, ⟨t.1 - 1, _⟩⟩, hadj.1, ?_⟩
            simpa only [Equiv.trans_apply, eGap.symm_apply_apply] using hL
          · refine Or.inr ⟨eGap ⟨j, ⟨t.1 + 1, ht_lt⟩⟩, hadj.2.1, ?_⟩
            simpa only [Equiv.trans_apply, eGap.symm_apply_apply] using hR⟩
    left_inv := fun ⟨g, _⟩ ↦ by apply Subtype.ext; ext x; simp
    right_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext x; simp }

private abbrev FiberMap (k s : ℕ) (a : Fin k → ℕ) :=
  {g : Fin s → Fin k // ∀ j : Fin k, (Finset.univ.filter (fun x ↦ g x = j)).card = a j}

private lemma take_sum_fin {k : ℕ} (K : List ℕ) (hlen : K.length = k) :
    ∀ m, m ≤ k → ∑ i : Fin m, K.getD i.1 0 = (K.take m).sum := by
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]
    rw [ih (Nat.le_of_succ_le hm), take_sum_succ K (hlen.symm ▸ hm)]; rfl

private lemma orderIsoOfFin_symm_val_eq {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    {m : ℕ} (hs : s₁ = s₂) (h₁ : s₁.card = m) (h₂ : s₂.card = m) (x₁ : ↑s₁) (x₂ : ↑s₂)
    (hx : x₁.1 = x₂.1) : (s₁.orderIsoOfFin h₁).symm x₁ = (s₂.orderIsoOfFin h₂).symm x₂ := by
  subst hs; congr 1; exact Subtype.ext hx

private noncomputable def sigmaEquivSplitInv {k s : ℕ} (a : Fin k → ℕ) (hsum : ∑ j : Fin k, a j = s)
    (p : FiberMap k s a × (∀ j : Fin k, Equiv.Perm (Fin (a j)))) :
    (Σ j : Fin k, Fin (a j)) ≃ Fin s :=
  let fFun : (Σ j : Fin k, Fin (a j)) → Fin s := fun q ↦
    ((Finset.univ.filter (fun x : Fin s ↦ p.1.1 x = q.1)).orderIsoOfFin (p.1.2 q.1)
      (p.2 q.1 q.2)).1
  Equiv.ofBijective fFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h; dsimp only [fFun] at h
    have hm₁ := ((Finset.univ.filter _).orderIsoOfFin (p.1.2 j₁) (p.2 j₁ t₁)).2
    have hm₂ := ((Finset.univ.filter _).orderIsoOfFin (p.1.2 j₂) (p.2 j₂ t₂)).2; rw [h] at hm₁
    have hj : j₁ = j₂ := ((Finset.mem_filter.mp hm₁).2).symm.trans (Finset.mem_filter.mp hm₂).2
    subst hj
    have ht := (p.2 j₁).injective
      (((Finset.univ.filter _).orderIsoOfFin (p.1.2 j₁)).injective (Subtype.ext h))
    subst ht; rfl, by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum⟩)

private noncomputable def sigmaEquivSplit {k s : ℕ} (a : Fin k → ℕ) (hsum : ∑ j : Fin k, a j = s) :
    ((Σ j : Fin k, Fin (a j)) ≃ Fin s) ≃ FiberMap k s a × (∀ j : Fin k, Equiv.Perm (Fin (a j))) :=
  let toF : ((Σ j : Fin k, Fin (a j)) ≃ Fin s) → _ := fun f ↦
    let g : Fin s → Fin k := fun x ↦ (f.symm x).1
    have hg : ∀ j : Fin k, (Finset.univ.filter (fun x ↦ g x = j)).card = a j := fun j ↦ by
      rw [← Fintype.card_fin (a j), ← Finset.card_univ]
      exact Finset.card_bij
        (fun x hx ↦ Fin.cast (congrArg a (Finset.mem_filter.mp hx).2) (f.symm x).2)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          apply f.symm.injective
          have h₁ : (f.symm x₁).1 = j := (Finset.mem_filter.mp hx₁).2
          have h₂ : (f.symm x₂).1 = j := (Finset.mem_filter.mp hx₂).2
          have hv : (f.symm x₁).2.1 = (f.symm x₂).2.1 := by simpa using congrArg Fin.val h
          rcases hfx₁ : f.symm x₁ with ⟨j₁, s₁⟩
          rcases hfx₂ : f.symm x₂ with ⟨j₂, s₂⟩
          rw [hfx₁] at h₁ hv; rw [hfx₂] at h₂ hv
          dsimp at h₁ h₂ hv; subst h₁; subst h₂
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hv)))
        (fun t _ ↦ ⟨f ⟨j, t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [g]; rw [f.symm_apply_apply]⟩, by
          apply Fin.ext; simp only [Fin.val_cast]
          exact congrArg (fun q : Σ j : Fin k, Fin (a j) ↦ q.2.1) (f.symm_apply_apply ⟨j, t⟩)⟩)
    let σ : ∀ j : Fin k, Equiv.Perm (Fin (a j)) := fun j ↦
      let fib := Finset.univ.filter (fun x : Fin s ↦ g x = j)
      (Equiv.ofBijective (fun t : Fin (a j) ↦ (⟨f ⟨j, t⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp only [g]; rw [f.symm_apply_apply]⟩⟩ : ↑fib))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (f.injective (congrArg Subtype.val h))).2,
            by rw [Fintype.card_fin, Fintype.card_coe, hg j]⟩)).trans
        (fib.orderIsoOfFin (hg j)).symm.toEquiv
    ⟨⟨g, hg⟩, σ⟩
  { toFun := toF
    invFun := sigmaEquivSplitInv a hsum
    left_inv := fun f ↦ by
      ext ⟨j, t⟩; dsimp only [toF, sigmaEquivSplitInv]
      simp only [Equiv.ofBijective_apply, Equiv.trans_apply, OrderIso.coe_toEquiv,
        OrderIso.apply_symm_apply]
    right_inv := fun ⟨⟨g, hg⟩, σ⟩ ↦ by
      let f := sigmaEquivSplitInv a hsum ⟨⟨g, hg⟩, σ⟩
      have hg_eq : (toF f).1.1 = g := funext fun x ↦ by
        dsimp only [toF, f, sigmaEquivSplitInv]
        have hsymm : f (f.symm x) = x := f.apply_symm_apply x
        rcases hfx : f.symm x with ⟨j₀, t₀⟩; rw [hfx] at hsymm
        have hm := ((Finset.univ.filter (fun y : Fin s ↦ g y = j₀)).orderIsoOfFin
          (hg j₀) (σ j₀ t₀)).2
        change (f ⟨j₀, t₀⟩) ∈ _ at hm; rw [hsymm] at hm
        change (f.symm x).1 = g x; rw [hfx]; exact ((Finset.mem_filter.mp hm).2).symm
      refine Prod.ext (Subtype.ext hg_eq) (funext fun j ↦ Equiv.ext fun t ↦ Fin.ext ?_)
      dsimp only [toF]
      have hfilt : Finset.univ.filter (fun x : Fin s ↦ (f.symm x).1 = j) =
          Finset.univ.filter (fun x : Fin s ↦ g x = j) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (congrFun hg_eq x) ▸ Iff.rfl
      let x₁ : ↑(Finset.univ.filter (fun x : Fin s ↦ (f.symm x).1 = j)) := ⟨f ⟨j, t⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]⟩⟩
      let x₂ : ↑(Finset.univ.filter (fun x : Fin s ↦ g x = j)) :=
        (Finset.univ.filter (fun x : Fin s ↦ g x = j)).orderIsoOfFin (hg j) (σ j t)
      have heq := orderIsoOfFin_symm_val_eq hfilt ((toF f).1.2 j) (hg j) x₁ x₂ rfl
      change (((Finset.univ.filter (fun x : Fin s ↦ (f.symm x).1 = j)).orderIsoOfFin _).symm
        x₁).1 = _
      rw [heq]; exact congrArg Fin.val (OrderIso.symm_apply_apply
        ((Finset.univ.filter (fun x : Fin s ↦ g x = j)).orderIsoOfFin (hg j)) (σ j t)) }

private lemma sigmaEquivSplit_symm_apply {k s : ℕ} (a : Fin k → ℕ) (hsum : ∑ j : Fin k, a j = s)
    (g : FiberMap k s a) (σ : ∀ j : Fin k, Equiv.Perm (Fin (a j))) (j : Fin k) (t : Fin (a j)) :
    (sigmaEquivSplit a hsum).symm (g, σ) ⟨j, t⟩ =
      ((Finset.univ.filter (fun x : Fin s ↦ g.1 x = j)).orderIsoOfFin (g.2 j) (σ j t)).1 := by
  change sigmaEquivSplitInv a hsum (g, σ) ⟨j, t⟩ = _
  dsimp only [sigmaEquivSplitInv]; rw [Equiv.ofBijective_apply]

private lemma card_partitionMap {k s : ℕ} (a : Fin k → ℕ) (hsum : ∑ j : Fin k, a j = s) :
    Fintype.card (FiberMap k s a) = Nat.multinomial Finset.univ a := by
  classical
  let e₀ : (Σ j : Fin k, Fin (a j)) ≃ Fin s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum)
  have heq_card : Fintype.card ((Σ j : Fin k, Fin (a j)) ≃ Fin s) = Nat.factorial s := by
    rw [Fintype.card_congr (Equiv.equivCongr e₀ (Equiv.refl (Fin s))), Fintype.card_perm,
      Fintype.card_fin]
  have hsplit := Fintype.card_congr (sigmaEquivSplit a hsum)
  rw [heq_card, Fintype.card_prod, Fintype.card_pi,
    Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.card_perm, Fintype.card_fin]] at hsplit
  have hspec := Nat.multinomial_spec Finset.univ a
  change (∏ i ∈ Finset.univ, Nat.factorial (a i)) * Nat.multinomial Finset.univ a =
    Nat.factorial (∑ i : Fin k, a i) at hspec
  rw [hsum] at hspec; rw [← hspec] at hsplit
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (by rw [← hsplit, Nat.mul_comm])

private lemma noGapInteriorPeak_iff_pi {k s : ℕ} (a : Fin k → ℕ) (hsum : ∑ j : Fin k, a j = s)
    (g : FiberMap k s a) (σ : ∀ j : Fin k, Equiv.Perm (Fin (a j))) :
    NoGapInteriorPeak a s ((sigmaEquivSplit a hsum).symm (g, σ)) ↔
      ∀ j : Fin k, NoInteriorPeak (σ j) := by
  refine forall_congr' fun j ↦ forall₂_congr fun t ht0 ↦ forall_congr' fun ht1 ↦ ?_
  simp only [sigmaEquivSplit_symm_apply]
  let iso := (Finset.univ.filter (fun x : Fin s ↦ g.1 x = j)).orderIsoOfFin (g.2 j)
  change (iso (σ j t)).1 < (iso _).1 ∨ (iso (σ j t)).1 < (iso _).1 ↔ _
  rw [show ((iso _).1 < (iso _).1) ↔ (iso _ < iso _) from Iff.rfl,
    show ((iso _).1 < (iso _).1) ↔ (iso _ < iso _) from Iff.rfl, iso.lt_iff_lt, iso.lt_iff_lt]

private def endIdx (m : ℕ) (b : Bool) : Fin (m + 1) := if b then Fin.last m else 0

private def insertEndTop {m : ℕ} (b : Bool) (σ' : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquiv' (endIdx m b)).trans (σ'.optionCongr.trans (finSuccEquiv' (Fin.last m)).symm)

private def eraseEndTop {m : ℕ} (b : Bool) (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) :=
  Equiv.removeNone ((finSuccEquiv' (endIdx m b)).symm.trans (σ.trans (finSuccEquiv' (Fin.last m))))

private lemma insertEndTop_at {m : ℕ} (b : Bool) (σ' : Equiv.Perm (Fin m)) :
    insertEndTop b σ' (endIdx m b) = Fin.last m := by simp [insertEndTop]

private lemma insertEndTop_symm_last {m : ℕ} (b : Bool) (σ' : Equiv.Perm (Fin m)) :
    (insertEndTop b σ').symm (Fin.last m) = endIdx m b :=
  (insertEndTop b σ').symm_apply_eq.mpr (insertEndTop_at b σ').symm

private lemma insertEndTop_succAbove {m : ℕ} (b : Bool) (σ' : Equiv.Perm (Fin m)) (j : Fin m) :
    insertEndTop b σ' ((endIdx m b).succAbove j) = (σ' j).castSucc := by simp [insertEndTop]

private lemma eraseEndTop_optionCongr {m : ℕ} (b : Bool) (σ : Equiv.Perm (Fin (m + 1)))
    (h : σ (endIdx m b) = Fin.last m) :
    (eraseEndTop b σ).optionCongr =
      (finSuccEquiv' (endIdx m b)).symm.trans (σ.trans (finSuccEquiv' (Fin.last m))) := by
  ext x; simp [eraseEndTop, map_equiv_removeNone, h]

private lemma eraseEndTop_apply {m : ℕ} (b : Bool) (σ : Equiv.Perm (Fin (m + 1)))
    (h : σ (endIdx m b) = Fin.last m) (j : Fin m) :
    (eraseEndTop b σ j).castSucc = σ ((endIdx m b).succAbove j) := by
  have h1 := DFunLike.congr_fun (eraseEndTop_optionCongr b σ h) (some j)
  simpa using congrArg (finSuccEquiv' (Fin.last m)).symm h1

private lemma peakPermStepEquiv_aux_cases {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hσ : NoInteriorPeak σ) : (σ.symm (Fin.last m)).1 = 0 ∨ (σ.symm (Fin.last m)).1 = m := by
  let p := σ.symm (Fin.last m); by_contra hnot
  have h0 : 0 < p.1 := Nat.pos_of_ne_zero (fun h ↦ hnot (Or.inl h))
  have hm' : p.1 + 1 < m + 1 := lt_of_le_of_ne p.isLt (fun h ↦ hnot (Or.inr (by omega)))
  have hp : σ p = Fin.last m := σ.apply_symm_apply _
  rcases hσ p h0 hm' with hL | hR <;> (rw [hp] at *; exact (Fin.le_last _).not_gt ‹_›)

private lemma noInteriorPeak_insertEndTop {m : ℕ} {b : Bool} {σ' : Equiv.Perm (Fin m)}
    (hσ' : NoInteriorPeak σ') : NoInteriorPeak (insertEndTop b σ') := by
  intro t ht0 ht1
  let atB : ∀ (x : Fin (m + 1)), x.1 = (endIdx m b).1 → insertEndTop b σ' x = Fin.last m :=
    fun x hx ↦ Fin.ext hx ▸ insertEndTop_at b σ'
  let succB : ∀ (x : Fin (m + 1)) (j : Fin m), x.1 = ((endIdx m b).succAbove j).1 →
      insertEndTop b σ' x = (σ' j).castSucc :=
    fun x j hx ↦ Fin.ext hx ▸ insertEndTop_succAbove b σ' j
  cases b
  · by_cases ht1' : t.1 = 1
    · left
      rw [succB t ⟨0, by omega⟩ (by simp [endIdx, ht1']),
        atB _ (by simp [endIdx, ht1'])]
      exact Fin.castSucc_lt_last _
    · have htm : t.1 < m := (by omega); let u : Fin m := ⟨t.1 - 1, by omega⟩
      rcases hσ' u (by dsimp [u]; omega) (by dsimp [u]; omega) with hL | hR
      · left; rw [succB t u (by simp [endIdx, u]; omega),
          succB _ ⟨t.1 - 2, by omega⟩ (by simp [endIdx]; omega)]; exact hL
      · right; rw [succB t u (by simp [endIdx, u]; omega),
          succB ⟨t.1 + 1, ht1⟩ ⟨t.1, htm⟩ (by simp [endIdx])]
        exact Fin.castSucc_lt_castSucc_iff.mpr
          (by simpa [show (⟨u.1 + 1, by dsimp [u]; omega⟩ : Fin m) = ⟨t.1, htm⟩ from
            Fin.ext (by dsimp [u]; omega)] using hR)
  · by_cases htm : t.1 + 1 = m
    · right; rw [succB t ⟨t.1, by omega⟩ (by simp [endIdx]), atB _ (by simp [endIdx, htm])]
      exact Fin.castSucc_lt_last _
    · rcases hσ' ⟨t.1, by omega⟩ ht0 (by dsimp; omega) with hL | hR
      · left; rw [succB t ⟨t.1, by omega⟩ (by simp [endIdx]),
          succB _ ⟨t.1 - 1, by omega⟩ (by simp [endIdx])]; exact hL
      · right; rw [succB t ⟨t.1, by omega⟩ (by simp [endIdx]),
          succB _ ⟨t.1 + 1, by omega⟩ (by simp [endIdx])]; exact hR

private lemma noInteriorPeak_eraseEndTop {m : ℕ} {b : Bool} {σ : Equiv.Perm (Fin (m + 1))}
    (h : σ (endIdx m b) = Fin.last m) (hσ : NoInteriorPeak σ) :
    NoInteriorPeak (eraseEndTop b σ) := by
  intro t ht0 ht1; cases b
  · rcases hσ t.succ (by dsimp; omega) (by dsimp; omega) with hL | hR
    · left; change ((eraseEndTop false σ t).castSucc).1 < ((eraseEndTop false σ _).castSucc).1
      rw [eraseEndTop_apply false σ h, eraseEndTop_apply false σ h]
      simpa [endIdx, show t.1 - 1 + 1 = t.1 from by omega] using hL
    · right; change ((eraseEndTop false σ t).castSucc).1 < ((eraseEndTop false σ _).castSucc).1
      rw [eraseEndTop_apply false σ h, eraseEndTop_apply false σ h]; simpa [endIdx] using hR
  · rcases hσ t.castSucc (by dsimp; omega) (by dsimp; omega) with hL | hR
    · left; change ((eraseEndTop true σ t).castSucc).1 < ((eraseEndTop true σ _).castSucc).1
      rw [eraseEndTop_apply true σ h, eraseEndTop_apply true σ h]; simpa [endIdx] using hL
    · right; change ((eraseEndTop true σ t).castSucc).1 < ((eraseEndTop true σ _).castSucc).1
      rw [eraseEndTop_apply true σ h, eraseEndTop_apply true σ h]; simpa [endIdx] using hR

private def peakPermStepEquiv {m : ℕ} (hm : 1 ≤ m) :
    {σ : Equiv.Perm (Fin (m + 1)) // NoInteriorPeak σ} ≃
      Bool × {σ' : Equiv.Perm (Fin m) // NoInteriorPeak σ'} where
  toFun := fun ⟨σ, hσ⟩ ↦
    if hp0 : (σ.symm (Fin.last m)).1 = 0 then
      have hσ0 : σ (endIdx m false) = Fin.last m := by
        have hp : σ.symm (Fin.last m) = endIdx m false := Fin.ext hp0
        nth_rw 1 [← hp]; rw [σ.apply_symm_apply]
      (false, ⟨eraseEndTop false σ, noInteriorPeak_eraseEndTop hσ0 hσ⟩)
    else
      have hσm : σ (endIdx m true) = Fin.last m := by
        have hp : σ.symm (Fin.last m) = endIdx m true :=
          Fin.ext ((peakPermStepEquiv_aux_cases σ hσ).resolve_left hp0)
        nth_rw 1 [← hp]; rw [σ.apply_symm_apply]
      (true, ⟨eraseEndTop true σ, noInteriorPeak_eraseEndTop hσm hσ⟩)
  invFun := fun ⟨b, ⟨σ', hσ'⟩⟩ ↦ ⟨insertEndTop b σ', noInteriorPeak_insertEndTop hσ'⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (by
    dsimp only; split_ifs with hp0
    · have hσ0 : σ (endIdx m false) = Fin.last m := by
        have hp : σ.symm (Fin.last m) = endIdx m false := Fin.ext hp0
        nth_rw 1 [← hp]; rw [σ.apply_symm_apply]
      ext x; change ((finSuccEquiv' (Fin.last m)).symm
        ((eraseEndTop false σ).optionCongr (finSuccEquiv' (endIdx m false) x))).1 = (σ x).1
      rw [eraseEndTop_optionCongr false σ hσ0]; simp
    · have hσm : σ (endIdx m true) = Fin.last m := by
        have hp : σ.symm (Fin.last m) = endIdx m true :=
          Fin.ext ((peakPermStepEquiv_aux_cases σ hσ).resolve_left hp0)
        nth_rw 1 [← hp]; rw [σ.apply_symm_apply]
      ext x; change ((finSuccEquiv' (Fin.last m)).symm
        ((eraseEndTop true σ).optionCongr (finSuccEquiv' (endIdx m true) x))).1 = (σ x).1
      rw [eraseEndTop_optionCongr true σ hσm]; simp)
  right_inv := fun ⟨b, ⟨σ', hσ'⟩⟩ ↦ by
    cases b <;> dsimp only
    · rw [dite_eq_left (by rw [insertEndTop_symm_last]; rfl)]
      refine Prod.ext rfl (Subtype.ext (Equiv.optionCongr_injective ?_))
      rw [eraseEndTop_optionCongr false _ (insertEndTop_at false σ')]; ext x; simp [insertEndTop]
    · have hm' : ((insertEndTop true σ').symm (Fin.last m)).1 = m := by
        rw [insertEndTop_symm_last]; rfl
      rw [dite_eq_right (by omega)]
      refine Prod.ext rfl (Subtype.ext (Equiv.optionCongr_injective ?_))
      rw [eraseEndTop_optionCongr true _ (insertEndTop_at true σ')]; ext x; simp [insertEndTop]

private lemma card_noInteriorPeak {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {σ : Equiv.Perm (Fin m) // NoInteriorPeak σ} = 2 ^ (m - 1) := by
  classical
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : Fintype.card {σ : Equiv.Perm (Fin 1) // NoInteriorPeak σ} =
          Fintype.card (Equiv.Perm (Fin 1)) := Fintype.card_congr
        ⟨Subtype.val, fun σ ↦ ⟨σ, fun t ht0 ht1 ↦ by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [h1, Fintype.card_perm, Fintype.card_fin]; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [Fintype.card_congr (peakPermStepEquiv hm1), Fintype.card_prod, Fintype.card_bool,
        ih hm1, Nat.add_sub_cancel, ← pow_succ', Nat.sub_add_cancel hm1]

/-- For `1 ≤ n` and `k ≤ ⌊n / 2⌋` such that `topPinnacleSet n k` is a pinnacle set of `C_n`, the
number of vertex labelings of `C_n` realizing `[n - k + 1, n]` is
`(k - 1)! * n * 2 ^ (n - 2 * k) * ∑ K ∈ posCompositionsOfLength k (n - k), multinomial K`. -/
theorem card_labelings_cycleGraph_topPinnacleSet {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2)
    (hS : IsPinnacleSet (SimpleGraph.cycleGraph n) (topPinnacleSet n k)) :
    Nat.card {lam : VertexLabeling (Fin n) //
        pinnacleSet (SimpleGraph.cycleGraph n) lam = topPinnacleSet n k} =
      Nat.factorial (k - 1) * n * 2 ^ (n - 2 * k) *
        ∑ K ∈ Combinatorics.posCompositionsOfLength k (n - k),
          Nat.multinomial Finset.univ (fun i : Fin k ↦ K.getD i.1 0) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_mem : n ∈ topPinnacleSet n k := by
    simpa [Fintype.card_fin] using card_mem_of_isPinnacleSet hS
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have hk_eq : k = 0 := (by omega)
    subst hk_eq; rw [topPinnacleSet_zero] at hn_mem; exact Finset.notMem_empty _ hn_mem
  have h2k : 2 * k ≤ n := (by omega)
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · have hn2 : n = 2 := (by omega); subst hn2; have hk1 : k = 1 := (by omega); subst hk1
    have hcomp : Combinatorics.posCompositionsOfLength 1 (2 - 1) = {[1]} := by
      rw [Combinatorics.posCompositionsOfLength_one_left]; simp
    have hall : ∀ lam : VertexLabeling (Fin 2),
        pinnacleSet (SimpleGraph.cycleGraph 2) lam = topPinnacleSet 2 1 := fun lam ↦ by
      rw [SimpleGraph.cycleGraph_two_eq_top, pinnacleSet_top]; decide
    have heq : Fintype.card {lam : VertexLabeling (Fin 2) //
        pinnacleSet (SimpleGraph.cycleGraph 2) lam = topPinnacleSet 2 1} =
        Fintype.card (VertexLabeling (Fin 2)) :=
      Fintype.card_congr ⟨Subtype.val, fun lam ↦ ⟨lam, hall lam⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let ePerm : VertexLabeling (Fin 2) ≃ Equiv.Perm (Fin 2) :=
      Equiv.equivCongr (Equiv.refl (Fin 2)) (Fin.castOrderIso (Fintype.card_fin 2)).toEquiv
    have hcard_lhs : Fintype.card {lam : VertexLabeling (Fin 2) //
        pinnacleSet (SimpleGraph.cycleGraph 2) lam = topPinnacleSet 2 1} = 2 := by
      rw [heq, Fintype.card_congr ePerm, Fintype.card_perm, Fintype.card_fin]; decide
    rw [hcomp, Finset.sum_singleton, hcard_lhs]; simp [Nat.multinomial]
  · have hrot := Fintype.card_congr (cycleRotEquiv (k := k) (by omega : 1 ≤ n))
    have hzero := Fintype.card_congr (lsetZeroEquivVerts hn3 hk_pos h2k)
    rw [hrot, Fintype.card_prod]; nth_rw 1 [Fintype.card_fin]; rw [hzero, Fintype.card_sigma]
    have hsum_reindex := Fintype.sum_equiv (validPinnVertsEquiv hn3 hk_pos (by omega)).symm
      (fun K ↦ Nat.factorial (k - 1) * (2 ^ (n - 2 * k) *
        Nat.multinomial Finset.univ (fun i : Fin k ↦ K.1.getD i.1 0)))
      (fun I ↦ Fintype.card ((↑(I.1.erase (topCycleVertex n (by omega))) ≃ Fin (k - 1)) ×
        {g : ↑((I.1)ᶜ : Finset (Fin n)) ≃ Fin (n - k) // NoComplPinnacle I.1 g}))
      fun ⟨K, hK⟩ ↦ by
        let I := pinnVertsOfComp hk_pos (by omega : k ≤ n) hK
        have hI_props := pinnVertsOfComp_props hn3 hk_pos (by omega) hK
        change _ = Fintype.card ((↑(I.erase (topCycleVertex n (by omega))) ≃ Fin (k - 1)) ×
          {g : ↑(Iᶜ : Finset (Fin n)) ≃ Fin (n - k) // NoComplPinnacle I g})
        have hperm1 : Fintype.card (↑(I.erase (topCycleVertex n (by omega))) ≃ Fin (k - 1)) =
            Nat.factorial (k - 1) := by
          let e₀ : ↑(I.erase (topCycleVertex n (by omega))) ≃ Fin (k - 1) := Fintype.equivOfCardEq
            (by rw [Fintype.card_coe, Finset.card_erase_of_mem hI_props.2.1, hI_props.1,
              Fintype.card_fin])
          rw [Fintype.card_congr (Equiv.equivCongr e₀ (Equiv.refl (Fin (k - 1)))),
            Fintype.card_perm, Fintype.card_fin]
        let a : Fin k → ℕ := fun i ↦ K.getD i.1 0
        rcases Combinatorics.mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, hpos, hsum⟩
        have ha_pos : ∀ j : Fin k, 1 ≤ a j := fun j ↦ by
          have hj_lt : j.1 < K.length := hlen.symm ▸ j.isLt
          dsimp only [a]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
          exact hpos _ (List.getElem_mem hj_lt)
        have hsum_a : ∑ j : Fin k, a j = n - k := by
          have h1 := take_sum_fin K hlen k le_rfl
          change ∑ j : Fin k, a j = _ at h1; rw [h1]; nth_rw 1 [← hlen]; rw [List.take_length, hsum]
        let eGap :
            {f : (Σ j : Fin k, Fin (a j)) ≃ Fin (n - k) // NoGapInteriorPeak a (n - k) f} ≃
              FiberMap k (n - k) a ×
                (∀ j : Fin k, {σ : Equiv.Perm (Fin (a j)) // NoInteriorPeak σ}) :=
          { toFun := fun ⟨f, hf⟩ ↦
              ⟨(sigmaEquivSplit a hsum_a f).1, fun j ↦ ⟨(sigmaEquivSplit a hsum_a f).2 j,
                (noGapInteriorPeak_iff_pi a hsum_a (sigmaEquivSplit a hsum_a f).1
                  (sigmaEquivSplit a hsum_a f).2).mp
                  (by have hinv : (sigmaEquivSplit a hsum_a).symm
                          ((sigmaEquivSplit a hsum_a f).1, (sigmaEquivSplit a hsum_a f).2) = f :=
                        (sigmaEquivSplit a hsum_a).left_inv f
                      rwa [hinv]) j⟩⟩
            invFun := fun ⟨g, σ⟩ ↦ ⟨(sigmaEquivSplit a hsum_a).symm (g, fun j ↦ (σ j).1),
              (noGapInteriorPeak_iff_pi a hsum_a g (fun j ↦ (σ j).1)).mpr fun j ↦ (σ j).2⟩
            left_inv := fun ⟨f, _⟩ ↦ Subtype.ext ((sigmaEquivSplit a hsum_a).left_inv f)
            right_inv := fun ⟨g, σ⟩ ↦ by
              have hr := (sigmaEquivSplit a hsum_a).apply_symm_apply (g, fun j ↦ (σ j).1)
              exact Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) hr))
                (funext fun j ↦ Subtype.ext (congrArg (fun p ↦ p.2 j) hr)) }
        have hgap_card :
            Fintype.card {g : ↑(Iᶜ : Finset (Fin n)) ≃ Fin (n - k) // NoComplPinnacle I g} =
              2 ^ (n - 2 * k) * Nat.multinomial Finset.univ a := by
          rw [Fintype.card_congr (gapPeakEquiv hn3 hk_pos (by omega) hK), Fintype.card_congr eGap,
            Fintype.card_prod, Fintype.card_pi, card_partitionMap a hsum_a,
            Finset.prod_congr rfl fun j _ ↦ card_noInteriorPeak (ha_pos j),
            Finset.prod_pow_eq_pow_sum]
          have hadd : ∑ j : Fin k, (a j - 1) + k = n - k := by
            calc ∑ j : Fin k, (a j - 1) + k = ∑ j : Fin k, (a j - 1) + ∑ _j : Fin k, 1 := by simp
              _ = ∑ j : Fin k, (a j - 1 + 1) := (Finset.sum_add_distrib).symm
              _ = ∑ j : Fin k, a j := Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (ha_pos j)
              _ = n - k := hsum_a
          rw [show ∑ j : Fin k, (a j - 1) = n - 2 * k from by omega, Nat.mul_comm]
        rw [Fintype.card_prod, hperm1, hgap_card]
    rw [← hsum_reindex, Finset.univ_eq_attach, Finset.sum_attach
      (Combinatorics.posCompositionsOfLength k (n - k)) fun K ↦
        Nat.factorial (k - 1) * (2 ^ (n - 2 * k) *
          Nat.multinomial Finset.univ (fun i : Fin k ↦ K.getD i.1 0)),
      ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Concrete verification of `card_labelings_cycleGraph_topPinnacleSet` on `C_4` with top pinnacle
set `{3, 4}` (`8` labelings) and `C_5` with top pinnacle set `{4, 5}` (`60` labelings). -/
theorem cycle_topPinnacleSet_labelings_checks :
    Nat.card {lam : VertexLabeling (Fin 4) //
        pinnacleSet (SimpleGraph.cycleGraph 4) lam = topPinnacleSet 4 2} = 8 ∧
      Nat.card {lam : VertexLabeling (Fin 5) //
        pinnacleSet (SimpleGraph.cycleGraph 5) lam = topPinnacleSet 5 2} = 60 := by
  have h4 := card_labelings_cycleGraph_topPinnacleSet (n := 4) (k := 2) (by decide) (by decide)
    (isPinnacleSet_cycleGraph_topPinnacleSet (by decide) (by decide) (by decide))
  have h5 := card_labelings_cycleGraph_topPinnacleSet (n := 5) (k := 2) (by decide) (by decide)
    (isPinnacleSet_cycleGraph_topPinnacleSet (by decide) (by decide) (by decide))
  have hc2 : Combinatorics.posCompositionsOfLength 2 (4 - 2) = {[1, 1]} := by
    rw [Combinatorics.posCompositionsOfLength_def, Combinatorics.posCompositions_two]; decide
  have hc3 : Combinatorics.posCompositionsOfLength 2 (5 - 2) = {[2, 1], [1, 2]} := by
    rw [Combinatorics.posCompositionsOfLength_def, Combinatorics.posCompositions_three]
    ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hlen⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp at hlen ⊢,
      fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rw [hc2, Finset.sum_singleton] at h4; rw [hc3, Finset.sum_pair (by decide)] at h5
  refine ⟨h4.trans ?_, h5.trans ?_⟩ <;>
    (simp only [Nat.multinomial, List.getD_eq_getElem?_getD, Fin.sum_univ_two, Fin.prod_univ_two,
      Nat.add_one_sub_one, Nat.factorial_one, one_mul]; decide)

end CycleTopPinnacleLabelings

end Papers.arxiv_2406_19562
