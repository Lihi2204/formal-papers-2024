module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Grzelec, Tomáš Madaras, Alfréd
   Onderko, "On uniqueness of packing of three copies of 2-factors", arXiv:2403.11721,
   https://arxiv.org/abs/2403.11721v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11721.Basic
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic

import Mathlib.Tactic.FinCases

/-!
# Edge-Subdivision Extension for K5-Free Three-Packings

This module proves the single-vertex edge-subdivision lemma (`obs_extension_K5_free`), iterated
subdivision along pairwise edge-disjoint matchings (`extendLastCycleList`), and the `C₃ → C₄,C₅,C₆`
triangle-extension step (`extendC3CxToC456`) using `SimpleGraph.subdivideEdge` from
`PaperLib.Combinatorics.GraphMinor.Subdivision.Basic`.

## Main declarations

- `Papers.arxiv_2403_11721.twoFactorEndIso`, `Papers.arxiv_2403_11721.IsLastCycleEdge`:
  separating the final cycle component of a `2`-factor.
- `Papers.arxiv_2403_11721.subdividePacking`,
  `Papers.arxiv_2403_11721.subdividePacking_isThreePacking`,
  `Papers.arxiv_2403_11721.subdividePacking_cliqueFree`,
  `Papers.arxiv_2403_11721.obs_extension_K5_free`: single-vertex edge subdivision preserving
  `K₅`-freeness.
- `Papers.arxiv_2403_11721.extendLastCycleList`,
  `Papers.arxiv_2403_11721.extendC3CxToC456`: iterated matching subdivision and small-cycle
  extension.

## Source correspondence

- `main.tex:268-280` (`Observation obs: extension_K5_free`): `obs_extension_K5_free`.
- `main.tex:282-284`: `extendLastCycleList`.
- `main.tex:329-336`: `extendC3CxToC456`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_11721

open SimpleGraph Finset
universe u

section EdgeSubdivision

public section

/-- Canonical isomorphism separating the final `q`-cycle summand of `twoFactor (B ++ [q])`. -/
@[expose] def twoFactorEndIso (B : List ℕ) (q : ℕ) :
    twoFactor (B ++ [q]) ≃g twoFactor B ⊕g SimpleGraph.cycleGraph q :=
  match B with
  | [] =>
    { toFun := Sum.elim Sum.inr Empty.elim, invFun := Sum.elim Empty.elim Sum.inl
      left_inv := fun | Sum.inl _ => rfl | Sum.inr e => e.elim
      right_inv := fun | Sum.inl e => e.elim | Sum.inr _ => rfl
      map_rel_iff' := fun {u v} ↦ by
        rcases u with u | u <;> rcases v with v | v <;>
          first | exact Iff.rfl | exact u.elim | exact v.elim }
  | _ :: ms => (Iso.sumCongr Iso.refl (twoFactorEndIso ms q)).trans Iso.sumAssoc.symm

/-- Evaluation of `(twoFactorEndIso [] q).symm (Sum.inr a)`. -/
lemma twoFactorEndIso_symm_inr_nil (q : ℕ) (a : Fin q) :
    (twoFactorEndIso [] q).symm (Sum.inr a) = Sum.inl a := rfl

/-- Evaluation of `(twoFactorEndIso (m :: ms) q).symm (Sum.inr a)`. -/
lemma twoFactorEndIso_symm_inr_cons (m : ℕ) (ms : List ℕ) (q : ℕ) (a : Fin q) :
    (twoFactorEndIso (m :: ms) q).symm (Sum.inr a) =
      Sum.inr ((twoFactorEndIso ms q).symm (Sum.inr a)) := by
  apply (twoFactorEndIso (m :: ms) q).injective; simp [twoFactorEndIso]; rfl

/-- An edge `(u, v)` lies on the `q`-cycle component of `twoFactor (B ++ [q])`. -/
def IsLastCycleEdge (B : List ℕ) (q : ℕ) {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ (φ : twoFactor (B ++ [q]) ≃g G) (a b : Fin q), (SimpleGraph.cycleGraph q).Adj a b ∧
    u = φ ((twoFactorEndIso B q).symm (Sum.inr a)) ∧
    v = φ ((twoFactorEndIso B q).symm (Sum.inr b))

/-- Definitional expansion of `IsLastCycleEdge`. -/
lemma isLastCycleEdge_def (B : List ℕ) (q : ℕ) {V : Type*} (G : SimpleGraph V) (u v : V) :
    IsLastCycleEdge B q G u v =
      (∃ (φ : twoFactor (B ++ [q]) ≃g G) (a b : Fin q), (SimpleGraph.cycleGraph q).Adj a b ∧
        u = φ ((twoFactorEndIso B q).symm (Sum.inr a)) ∧
        v = φ ((twoFactorEndIso B q).symm (Sum.inr b))) := propext Iff.rfl

/-- Logical characterization of `IsLastCycleEdge`. -/
@[simp, grind =]
lemma isLastCycleEdge_iff (B : List ℕ) (q : ℕ) {V : Type*} (G : SimpleGraph V) (u v : V) :
    IsLastCycleEdge B q G u v ↔
      ∃ (φ : twoFactor (B ++ [q]) ≃g G) (a b : Fin q), (SimpleGraph.cycleGraph q).Adj a b ∧
        u = φ ((twoFactorEndIso B q).symm (Sum.inr a)) ∧
        v = φ ((twoFactorEndIso B q).symm (Sum.inr b)) := Iff.rfl

/-- Subdividing one selected edge `s(u i, v i)` in each color of a three-packing onto a shared
vertex `Sum.inr ()`. -/
@[expose] def subdividePacking {V : Type*} (H : Fin 3 → SimpleGraph V) (u v : Fin 3 → V) :
    Fin 3 → SimpleGraph (V ⊕ Unit) := fun i ↦ SimpleGraph.subdivideEdge (H i) s(u i, v i)

/-- Definitional expansion of `subdividePacking`. -/
lemma subdividePacking_def {V : Type*} (H : Fin 3 → SimpleGraph V) (u v : Fin 3 → V) :
    subdividePacking H u v = fun i ↦ SimpleGraph.subdivideEdge (H i) s(u i, v i) := rfl

/-- Evaluation of `subdividePacking` at color `i`. -/
@[simp] lemma subdividePacking_apply {V : Type*} (H : Fin 3 → SimpleGraph V) (u v : Fin 3 → V)
    (i : Fin 3) :
    subdividePacking H u v i = SimpleGraph.subdivideEdge (H i) s(u i, v i) := rfl

end

private lemma cycleGraph_adj_iff_mod {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    (SimpleGraph.cycleGraph m).Adj a b ↔
      ((a.val + 1) % m = b.val ∨ (b.val + 1) % m = a.val) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hlt : ∀ x y : Fin (k + 3),
      (y - x).val = 1 ↔ (x.val + 1) % (k + 3) = y.val := fun x y ↦ by
    have ho : (1 : Fin (k + 3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k + 3)
    have h1 : (y - x).val = 1 ↔ y = x + 1 := ⟨fun h ↦ (eq_add_of_sub_eq
      (Fin.ext (h.trans ho.symm))).trans (add_comm _ _), fun h ↦ by subst h; simp⟩
    rw [h1, Fin.ext_iff, Fin.val_add, ho, eq_comm]
  rw [hlt a b, hlt b a, or_comm]

private lemma mod_succ_eq {n : ℕ} (hn : 0 < n) (z : Fin n) :
    (z.val + 1) % n = if z.val = n - 1 then 0 else z.val + 1 := by
  split_ifs with hz
  · rw [hz, show n - 1 + 1 = n by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private def cycleGraphAddIso (m : ℕ) (s₀ : Fin (m + 3)) :
    SimpleGraph.cycleGraph (m + 3) ≃g SimpleGraph.cycleGraph (m + 3) where
  toEquiv := Equiv.addRight s₀; map_rel_iff' := by simp [SimpleGraph.cycleGraph_adj]

private def subdivideFinEquiv (q : ℕ) : Fin (q + 1) ≃ Fin q ⊕ Unit where
  toFun i := if h : i.val < q then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
  invFun := Sum.elim (fun k ↦ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (fun _ ↦ ⟨q, Nat.lt_succ_self q⟩)
  left_inv i := by by_cases h : i.val < q <;> simp [h, Fin.ext_iff]; omega
  right_inv := fun | Sum.inl _ => by simp | Sum.inr () => by simp

private def subdivideCycleIso (m : ℕ) : SimpleGraph.cycleGraph (m + 4) ≃g
    SimpleGraph.subdivideEdge (SimpleGraph.cycleGraph (m + 3)) s(⟨m + 2, by omega⟩, 0) where
  toEquiv := subdivideFinEquiv (m + 3)
  map_rel_iff' {x y} := by
    rw [cycleGraph_adj_iff_mod (by omega)]
    have hx' := mod_succ_eq (by omega) x; have hy' := mod_succ_eq (by omega) y
    by_cases hx : x.val < m + 3 <;> by_cases hy : y.val < m + 3
    · simp only [subdivideFinEquiv, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte,
        SimpleGraph.subdivideEdge_adj_inl_inl, cycleGraph_adj_iff_mod (m := m + 3) (by omega),
        ne_eq, Sym2.eq_iff, Fin.ext_iff, Fin.val_zero]
      rw [mod_succ_eq (by omega) ⟨x.val, hx⟩, mod_succ_eq (by omega) ⟨y.val, hy⟩, hx', hy']
      dsimp only; split_ifs <;> omega
    · simp only [subdivideFinEquiv, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte,
        SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff, Fin.ext_iff, Fin.val_zero]
      rw [hx', hy', show y.val = m + 3 by omega]; split_ifs <;> omega
    · simp only [subdivideFinEquiv, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte,
        SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff, Fin.ext_iff, Fin.val_zero]
      rw [hx', hy', show x.val = m + 3 by omega]; split_ifs <;> omega
    · simp [subdivideFinEquiv, show x.val = m + 3 by omega, show y.val = m + 3 by omega]

private lemma cycleGraph_adj_shift {m : ℕ} {a b : Fin (m + 3)}
    (hab : (SimpleGraph.cycleGraph (m + 3)).Adj a b) :
    let s₀ : Fin (m + 3) := if a - b = 1 then a else b
    s(a, b) = s(cycleGraphAddIso m s₀ ⟨m + 2, by omega⟩, cycleGraphAddIso m s₀ 0) := by
  intro s₀; rw [SimpleGraph.cycleGraph_adj] at hab
  have hlast : (⟨m + 2, by omega⟩ : Fin (m + 3)) = -1 := by ext; simp [Fin.val_neg]
  by_cases h : a - b = 1
  · have hb : b = -1 + a := by rw [← sub_eq_neg_add, ← h, sub_sub_cancel]
    rw [Sym2.eq_swap]; change s(b, a) = s(⟨m + 2, by omega⟩ + s₀, 0 + s₀)
    rw [show s₀ = a by simp [s₀, h], hlast, hb]; simp
  · have ha : a = -1 + b := by rw [← sub_eq_neg_add, ← hab.resolve_left h, sub_sub_cancel]
    change s(a, b) = s(⟨m + 2, by omega⟩ + s₀, 0 + s₀)
    rw [show s₀ = b by simp [s₀, h], hlast, ha]; simp

private def subdivideEdgeIsoAux {B : List ℕ} {m : ℕ} {V : Type*} {G : SimpleGraph V} {u v : V}
    (φ : twoFactor (B ++ [m + 3]) ≃g G) {a b : Fin (m + 3)}
    (hab : (SimpleGraph.cycleGraph (m + 3)).Adj a b)
    (hu : u = φ ((twoFactorEndIso B (m + 3)).symm (Sum.inr a)))
    (hv : v = φ ((twoFactorEndIso B (m + 3)).symm (Sum.inr b))) :
    twoFactor (B ++ [m + 4]) ≃g SimpleGraph.subdivideEdge G s(u, v) :=
  let s₀ : Fin (m + 3) := if a - b = 1 then a else b
  let ψ : twoFactor B ⊕g SimpleGraph.cycleGraph (m + 3) ≃g G :=
    (Iso.sumCongr Iso.refl (cycleGraphAddIso m s₀)).trans ((twoFactorEndIso B (m + 3)).symm.trans φ)
  have huv_sym : s(u, v) = s(ψ (Sum.inr ⟨m + 2, by omega⟩), ψ (Sum.inr 0)) := by
    rw [hu, hv]; simpa [Sym2.map_mk, ψ, s₀] using
      congrArg (Sym2.map fun k ↦ φ ((twoFactorEndIso B (m + 3)).symm (Sum.inr k)))
        (cycleGraph_adj_shift hab)
  have heq_inl : ∀ x, ¬ (ψ (Sum.inl x) = u ∨ ψ (Sum.inl x) = v) := fun x h ↦ by
    have hm : ψ (Sum.inl x) ∈ s(ψ (Sum.inr ⟨m + 2, by omega⟩), ψ (Sum.inr 0)) :=
      huv_sym ▸ by simp [h]
    rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact Sum.inl_ne_inr (ψ.injective h1)
  have hmem_uv : ∀ z : Fin (m + 3),
      (ψ (Sum.inr z) = u ∨ ψ (Sum.inr z) = v) ↔ z = ⟨m + 2, by omega⟩ ∨ z = 0 := fun z ↦ by
    have hmem := iff_of_eq (congrArg (fun s ↦ ψ (Sum.inr z) ∈ s) huv_sym)
    simp only [Sym2.mem_iff] at hmem
    exact hmem.trans ⟨fun h ↦ h.imp (fun h1 ↦ Sum.inr.inj (ψ.injective h1))
      (fun h1 ↦ Sum.inr.inj (ψ.injective h1)), fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  let hequiv : TwoFactorVertex B ⊕ (Fin (m + 3) ⊕ Unit) ≃ V ⊕ Unit :=
    { toFun := Sum.elim (fun x ↦ Sum.inl (ψ (Sum.inl x))) (Sum.map (fun k ↦ ψ (Sum.inr k)) id)
      invFun := fun
        | Sum.inr () => Sum.inr (Sum.inr ())
        | Sum.inl w => match ψ.symm w with
          | Sum.inl x => Sum.inl x
          | Sum.inr k => Sum.inr (Sum.inl k)
      left_inv := fun
        | Sum.inl _ => by simp
        | Sum.inr (Sum.inr ()) => rfl
        | Sum.inr (Sum.inl _) => by simp
      right_inv := fun | Sum.inr () => rfl | Sum.inl w => (by
        rcases h : ψ.symm w with x | k <;>
          have hw := (ψ.apply_symm_apply w).symm.trans (congrArg ψ h) <;> simp [hw]) }
  let sumIso : twoFactor B ⊕g SimpleGraph.subdivideEdge (SimpleGraph.cycleGraph (m + 3))
      s(⟨m + 2, by omega⟩, 0) ≃g SimpleGraph.subdivideEdge G s(u, v) :=
    { toEquiv := hequiv
      map_rel_iff' {p₁ p₂} := by
        rcases p₁ with x₁ | (k₁ | u₁) <;> rcases p₂ with x₂ | (k₂ | u₂)
        · simp only [Equiv.coe_fn_mk, hequiv, Sum.elim_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
            sum_adj_inl]
          have hne : s(ψ (Sum.inl x₁), ψ (Sum.inl x₂)) ≠ s(u, v) := fun h ↦
            heq_inl x₁ (by have := congrArg (fun s ↦ ψ (Sum.inl x₁) ∈ s) h; simp_all)
          simp [ψ.map_rel_iff, hne]
        · simp [hequiv, sum_adj, ψ.map_rel_iff]
        · cases u₂
          simp [hequiv, sum_adj, Sym2.mem_iff, heq_inl x₁]
        · simp [hequiv, sum_adj, ψ.map_rel_iff]
        · simp only [Equiv.coe_fn_mk, hequiv, Sum.elim_inr, Sum.map_inl,
            SimpleGraph.subdivideEdge_adj_inl_inl, sum_adj_inr]
          have hadj := ψ.map_rel_iff (a := Sum.inr k₁) (b := Sum.inr k₂)
          have hsym : s(ψ (Sum.inr k₁), ψ (Sum.inr k₂)) = s(u, v) ↔
              s(k₁, k₂) = s(⟨m + 2, by omega⟩, (0 : Fin (m + 3))) := by
            rw [huv_sym]; constructor <;> intro h <;>
              rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Sum.inr.inj (ψ.injective h1), Sum.inr.inj (ψ.injective h2)]
            · rw [Sym2.eq_swap, Sum.inr.inj (ψ.injective h1), Sum.inr.inj (ψ.injective h2)]
            · simp [h1, h2]
            · simp [h1, h2, Sym2.eq_swap]
          simp [hadj, ne_eq, hsym]
        · cases u₂
          simpa [hequiv, sum_adj, SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff] using
            hmem_uv k₁
        · cases u₁
          simp [hequiv, sum_adj, Sym2.mem_iff, heq_inl x₂]
        · cases u₁
          simpa [hequiv, sum_adj, SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff] using
            hmem_uv k₂
        · cases u₁; cases u₂
          simp [hequiv] }
  (twoFactorEndIso B (m + 4)).trans ((Iso.sumCongr Iso.refl (subdivideCycleIso m)).trans sumIso)

private def subdivideEdgeIso {B : List ℕ} {q : ℕ} (hq : 3 ≤ q) {V : Type*} {G : SimpleGraph V}
    {u v : V} (φ : twoFactor (B ++ [q]) ≃g G) {a b : Fin q}
    (hab : (SimpleGraph.cycleGraph q).Adj a b)
    (hu : u = φ ((twoFactorEndIso B q).symm (Sum.inr a)))
    (hv : v = φ ((twoFactorEndIso B q).symm (Sum.inr b))) :
    twoFactor (B ++ [q + 1]) ≃g SimpleGraph.subdivideEdge G s(u, v) := match q, hq with
  | 0, h | 1, h | 2, h => absurd h (by omega) | _ + 3, _ => subdivideEdgeIsoAux φ hab hu hv

section PrivSubdiv

variable {B : List ℕ} {q : ℕ} (hq : 3 ≤ q) {V : Type*} {G : SimpleGraph V} {u v : V}
  (φ : twoFactor (B ++ [q]) ≃g G) {a b : Fin q} (hab : (SimpleGraph.cycleGraph q).Adj a b)
  (hu : u = φ ((twoFactorEndIso B q).symm (Sum.inr a)))
  (hv : v = φ ((twoFactorEndIso B q).symm (Sum.inr b)))

private lemma subdivideEdgeIso_apply_inl (x : TwoFactorVertex B) :
    subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inl x)) =
      Sum.inl (φ ((twoFactorEndIso B q).symm (Sum.inl x))) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  simp [subdivideEdgeIso, subdivideEdgeIsoAux]

private lemma subdivideEdgeIso_extract {x y : V ⊕ Unit}
    (hxy : (SimpleGraph.subdivideEdge G s(u, v)).Adj x y)
    (hx : ∀ w : TwoFactorVertex B, x ≠ Sum.inl (φ ((twoFactorEndIso B q).symm (Sum.inl w))))
    (hy : ∀ w : TwoFactorVertex B, y ≠ Sum.inl (φ ((twoFactorEndIso B q).symm (Sum.inl w)))) :
    ∃ c d : Fin (q + 1), (SimpleGraph.cycleGraph (q + 1)).Adj c d ∧
      x = subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inr c)) ∧
      y = subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inr d)) := by
  let φ' := subdivideEdgeIso hq φ hab hu hv
  have hnot : ∀ z, (∀ w, z ≠ Sum.inl (φ ((twoFactorEndIso B q).symm (Sum.inl w)))) →
      ∀ w, φ'.symm z ≠ (twoFactorEndIso B (q + 1)).symm (Sum.inl w) := fun z hz w h ↦
    hz w ((φ'.apply_symm_apply z).symm.trans
      ((congrArg φ' h).trans (subdivideEdgeIso_apply_inl hq φ hab hu hv w)))
  rcases hce : twoFactorEndIso B (q + 1) (φ'.symm x) with w | c
  · exact (hnot x hx w ((twoFactorEndIso B (q + 1)).symm_apply_eq.mpr hce.symm).symm).elim
  · rcases hde : twoFactorEndIso B (q + 1) (φ'.symm y) with w | d
    · exact (hnot y hy w ((twoFactorEndIso B (q + 1)).symm_apply_eq.mpr hde.symm).symm).elim
    · have hc := ((twoFactorEndIso B (q + 1)).symm_apply_eq.mpr hce.symm).symm
      have hd := ((twoFactorEndIso B (q + 1)).symm_apply_eq.mpr hde.symm).symm
      refine ⟨c, d, ?_, hc ▸ (φ'.apply_symm_apply x).symm, hd ▸ (φ'.apply_symm_apply y).symm⟩
      have hadj' := φ'.symm.map_rel_iff.mpr hxy; rw [hc, hd] at hadj'
      simpa using (twoFactorEndIso B (q + 1)).symm.map_rel_iff.mp hadj'

private lemma subdivideEdgeIso_preserves_lastCycle (p₁ p₂ : V) {a' b' : Fin q}
    (ha'b' : (SimpleGraph.cycleGraph q).Adj a' b')
    (hp₁ : p₁ = φ ((twoFactorEndIso B q).symm (Sum.inr a')))
    (hp₂ : p₂ = φ ((twoFactorEndIso B q).symm (Sum.inr b'))) (hne : s(p₁, p₂) ≠ s(u, v)) :
    ∃ c d : Fin (q + 1), (SimpleGraph.cycleGraph (q + 1)).Adj c d ∧
      Sum.inl p₁ =
        subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inr c)) ∧
      Sum.inl p₂ =
        subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inr d)) := by
  refine subdivideEdgeIso_extract hq φ hab hu hv
    ((SimpleGraph.subdivideEdge_adj_inl_inl G s(u, v) p₁ p₂).mpr
      ⟨hp₁ ▸ hp₂ ▸ φ.map_rel_iff.mpr
        ((twoFactorEndIso B q).symm.map_rel_iff.mpr (sum_adj_inr.mpr ha'b')), hne⟩)
    ?_ ?_ <;> intro w h
  · exact Sum.inr_ne_inl ((twoFactorEndIso B q).symm.injective
      (φ.injective (hp₁.symm.trans (Sum.inl.inj h))))
  · exact Sum.inr_ne_inl ((twoFactorEndIso B q).symm.injective
      (φ.injective (hp₂.symm.trans (Sum.inl.inj h))))

private lemma subdivideEdgeIso_new_edges :
    (∃ c d : Fin (q + 1), (SimpleGraph.cycleGraph (q + 1)).Adj c d ∧
      Sum.inl u =
        subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inr c)) ∧
      Sum.inr () =
        subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inr d))) ∧
    (∃ c d : Fin (q + 1), (SimpleGraph.cycleGraph (q + 1)).Adj c d ∧
      Sum.inr () =
        subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inr c)) ∧
      Sum.inl v =
        subdivideEdgeIso hq φ hab hu hv ((twoFactorEndIso B (q + 1)).symm (Sum.inr d))) :=
  let hnot : ∀ z, (z = u ∨ z = v) → ∀ w : TwoFactorVertex B,
      (Sum.inl z : V ⊕ Unit) ≠ Sum.inl (φ ((twoFactorEndIso B q).symm (Sum.inl w))) :=
    fun z hz w h ↦ by
      rcases hz with rfl | rfl
      · exact Sum.inr_ne_inl ((twoFactorEndIso B q).symm.injective
          (φ.injective (hu.symm.trans (Sum.inl.inj h))))
      · exact Sum.inr_ne_inl ((twoFactorEndIso B q).symm.injective
          (φ.injective (hv.symm.trans (Sum.inl.inj h))))
  ⟨subdivideEdgeIso_extract hq φ hab hu hv
      ((SimpleGraph.subdivideEdge_adj_inl_inr G s(u, v) u ()).mpr (Sym2.mem_mk_left u v))
      (hnot u (Or.inl rfl)) (fun _ ↦ by simp),
   subdivideEdgeIso_extract hq φ hab hu hv
      ((SimpleGraph.subdivideEdge_adj_inr_inl G s(u, v) () v).mpr (Sym2.mem_mk_right u v))
      (fun _ ↦ by simp) (hnot v (Or.inr rfl))⟩

end PrivSubdiv

public section

/-- `subdividePacking` produces a valid three-packing of `twoFactor (B ++ [q + 1])`. -/
theorem subdividePacking_isThreePacking {B : List ℕ} {q : ℕ} (hq : 3 ≤ q) {V : Type*}
    {H : Fin 3 → SimpleGraph V} (hH : IsThreePacking (twoFactor (B ++ [q])) H) {u v : Fin 3 → V}
    (hlast : ∀ i : Fin 3, IsLastCycleEdge B q (H i) (u i) (v i))
    (hdisj : ([u 0, v 0, u 1, v 1, u 2, v 2] : List V).Nodup) :
    IsThreePacking (twoFactor (B ++ [q + 1])) (subdividePacking H u v) := by
  have hne : ∀ {p r : Fin 3}, p ≠ r → u p ≠ u r ∧ u p ≠ v r ∧ v p ≠ u r ∧ v p ≠ v r := by
    intro p r hpr; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hdisj
    fin_cases p <;> fin_cases r <;> dsimp only <;>
      first | exact (hpr rfl).elim | (refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp_all)
  rw [isThreePacking_iff]
  refine ⟨fun i ↦ let ⟨φ, a, b, hab, hu, hv⟩ := hlast i; ⟨subdivideEdgeIso hq φ hab hu hv⟩,
    fun i j hij ↦ ?_⟩
  dsimp only; rw [SimpleGraph.disjoint_left]; intro x y hx hy
  rcases x with a | p <;> rcases y with b | q'
  · simp only [subdividePacking_apply, SimpleGraph.subdivideEdge_adj_inl_inl] at hx hy
    exact SimpleGraph.disjoint_left.mp (hH.disjoint hij) a b hx.1 hy.1
  · cases q'
    simp only [subdividePacking_apply, SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff] at hx hy
    obtain ⟨_, _, _, _⟩ := hne hij; rcases hx with rfl | rfl <;> rcases hy with _ | _ <;> simp_all
  · cases p
    simp only [subdividePacking_apply, SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff] at hx hy
    obtain ⟨_, _, _, _⟩ := hne hij; rcases hx with rfl | rfl <;> rcases hy with _ | _ <;> simp_all
  · exact SimpleGraph.subdivideEdge_adj_inr_inr (H i) s(u i, v i) p q' hx

/-- `subdividePacking` preserves `K₅`-freeness whenever the subdivided pairs are edges of their
respective factors. -/
theorem subdividePacking_cliqueFree {V : Type*} {H : Fin 3 → SimpleGraph V}
    (hdisj_H : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hk5 : (packingGraph H).CliqueFree 5)
    {u v : Fin 3 → V} (hadj : ∀ i : Fin 3, (H i).Adj (u i) (v i)) :
    (packingGraph (subdividePacking H u v)).CliqueFree 5 := by
  classical
  intro S ⟨hclique, hcard⟩
  by_cases hnone : Sum.inr () ∈ S
  · let T : Finset (V ⊕ Unit) := S.erase (Sum.inr ())
    have hTcard : T.card = 4 := by rw [Finset.card_erase_of_mem hnone, hcard]
    have hTmem : ∀ x ∈ T, ∃ i : Fin 3, x = Sum.inl (u i) ∨ x = Sum.inl (v i) := fun x hx ↦ by
      have hxne := Finset.ne_of_mem_erase hx
      obtain ⟨i, hi⟩ := packingGraph_adj.mp (hclique hnone (Finset.erase_subset _ _ hx) hxne.symm)
      rcases x with a | p
      · refine ⟨i, ?_⟩
        exact (Sym2.mem_iff.mp ((SimpleGraph.subdivideEdge_adj_inr_inl (H i) s(u i, v i) () a).mp
          hi)).imp (congrArg Sum.inl) (congrArg Sum.inl)
      · cases p; exact (hxne rfl).elim
    choose f hf using fun x : T ↦ hTmem x.1 x.2
    obtain ⟨x, y, hxy, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [hTcard])
    let i : Fin 3 := f x; have hne_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hfx := hf x; have hfy : y.1 = Sum.inl (u i) ∨ y.1 = Sum.inl (v i) := by
      simpa [i, hfeq] using hf y
    have huv : (packingGraph (subdividePacking H u v)).Adj (Sum.inl (u i)) (Sum.inl (v i)) := by
      rcases hfx with hx1 | hx1 <;> rcases hfy with hy1 | hy1
      · exact (hne_val (hx1.trans hy1.symm)).elim
      · exact hx1 ▸ hy1 ▸
          hclique (Finset.erase_subset _ _ x.2) (Finset.erase_subset _ _ y.2) hne_val
      · exact hx1 ▸ hy1 ▸
          (hclique (Finset.erase_subset _ _ x.2) (Finset.erase_subset _ _ y.2) hne_val).symm
      · exact (hne_val (hx1.trans hy1.symm)).elim
    obtain ⟨j, hj⟩ := packingGraph_adj.mp huv
    simp only [subdividePacking_apply, SimpleGraph.subdivideEdge_adj_inl_inl] at hj
    by_cases hij : i = j
    · subst hij; exact hj.2 rfl
    · exact SimpleGraph.disjoint_left.mp (hdisj_H hij) (u i) (v i) (hadj i) hj.1
  · let S' : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
    have hmap : S'.map ⟨Sum.inl, Sum.inl_injective⟩ = S := by
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk, S']
      refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ?_⟩
      rcases x with a | p
      · exact ⟨a, hx, rfl⟩
      · cases p; exact (hnone hx).elim
    have hS' : (packingGraph H).IsClique (S' : Set V) := fun a ha b hb hab ↦ by
      have hadj' := hclique (hmap ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        (hmap ▸ Finset.mem_map.mpr ⟨b, hb, rfl⟩) (fun h ↦ hab (Sum.inl.inj h))
      rw [packingGraph_adj] at hadj' ⊢; obtain ⟨i, hi⟩ := hadj'
      exact ⟨i, ((SimpleGraph.subdivideEdge_adj_inl_inl _ _ _ _).mp hi).1⟩
    exact hk5 S' ⟨hS', by
      rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩, hmap, hcard]⟩

/-- Given a `K₅`-free three-copy packing of `twoFactor (B ++ [q])` (`3 ≤ q`) and three independent
edges (a matching) lying on the `q`-cycle component in the three factors, subdividing those three
edges with one new vertex produces a `K₅`-free three-copy packing of `twoFactor (B ++ [q + 1])`. -/
theorem obs_extension_K5_free {B : List ℕ} {q : ℕ} (hq : 3 ≤ q) {V : Type*}
    {H : Fin 3 → SimpleGraph V} (hH : IsThreePacking (twoFactor (B ++ [q])) H)
    (hk5 : (packingGraph H).CliqueFree 5) {x₁ x₂ y₁ y₂ z₁ z₂ : V}
    (hx : IsLastCycleEdge B q (H 0) x₁ x₂) (hy : IsLastCycleEdge B q (H 1) y₁ y₂)
    (hz : IsLastCycleEdge B q (H 2) z₁ z₂)
    (hdisj : ([x₁, x₂, y₁, y₂, z₁, z₂] : List V).Nodup) :
    ∃ H' : Fin 3 → SimpleGraph (V ⊕ Unit),
      IsThreePacking (twoFactor (B ++ [q + 1])) H' ∧ (packingGraph H').CliqueFree 5 := by
  let u : Fin 3 → V := ![x₁, y₁, z₁]; let v : Fin 3 → V := ![x₂, y₂, z₂]
  have hlast : ∀ i : Fin 3, IsLastCycleEdge B q (H i) (u i) (v i) := fun i ↦ by
    fin_cases i <;> assumption
  have hadj : ∀ i : Fin 3, (H i).Adj (u i) (v i) := fun i ↦ by
    obtain ⟨φ, a, b, hab, hu, hv⟩ := hlast i; rw [hu, hv, φ.map_rel_iff]
    exact (twoFactorEndIso B q).symm.map_rel_iff.mpr (sum_adj_inr.mpr hab)
  exact ⟨subdividePacking H u v,
    subdividePacking_isThreePacking hq hH hlast (by simpa [u, v] using hdisj),
    subdividePacking_cliqueFree (fun _ _ hij ↦ hH.disjoint hij) hk5 hadj⟩

/-- Iterated edge subdivision along a list of pairwise edge-disjoint three-factor matchings on the
final `q`-cycle component, preserving `K₅`-freeness and embedding the prefix cycles `B`. -/
theorem extendLastCycleList {B : List ℕ} (target : ℕ) :
    ∀ (n : ℕ) {V₀ : Type u} (edges : List (Fin 3 → V₀ × V₀)), edges.length = n →
      ∀ {q : ℕ}, 3 ≤ q → q + n = target → ∀ {H₀ : Fin 3 → SimpleGraph V₀},
        IsThreePacking (twoFactor (B ++ [q])) H₀ → (packingGraph H₀).CliqueFree 5 →
        (φ₀ : ∀ i : Fin 3, twoFactor (B ++ [q]) ≃g H₀ i) →
        (∀ e ∈ edges, ([(e 0).1, (e 0).2, (e 1).1, (e 1).2, (e 2).1, (e 2).2] : List V₀).Nodup) →
        (∀ e ∈ edges, ∀ i : Fin 3, ∃ a b : Fin q, (SimpleGraph.cycleGraph q).Adj a b ∧
          (e i).1 = φ₀ i ((twoFactorEndIso B q).symm (Sum.inr a)) ∧
          (e i).2 = φ₀ i ((twoFactorEndIso B q).symm (Sum.inr b))) →
        (edges.Pairwise fun e₁ e₂ ↦ ∀ i : Fin 3, s((e₁ i).1, (e₁ i).2) ≠ s((e₂ i).1, (e₂ i).2)) →
        ∃ (V : Type u) (emb : V₀ ↪ V) (H : Fin 3 → SimpleGraph V)
          (φ : ∀ i : Fin 3, twoFactor (B ++ [target]) ≃g H i),
          IsThreePacking (twoFactor (B ++ [target])) H ∧ (packingGraph H).CliqueFree 5 ∧
          ∀ i x, φ i ((twoFactorEndIso B target).symm (Sum.inl x)) =
            emb (φ₀ i ((twoFactorEndIso B q).symm (Sum.inl x)))
  | 0, V₀, _, _, q, _, htarget, H₀, hH₀, hk5, φ₀, _, _, _ => by
    obtain rfl : q = target := by omega
    exact ⟨V₀, Function.Embedding.refl V₀, H₀, φ₀, hH₀, hk5, fun _ _ ↦ rfl⟩
  | k + 1, V₀, edges, hlen, q, hq, htarget, H₀, hH₀, hk5, φ₀, hnodup, hedges, hdiff => by
    cases edges with
    | nil => simp at hlen
    | cons m rest =>
      have hrest_len : rest.length = k := by simp only [List.length_cons] at hlen; omega
      have hedges_m := hedges m (by simp)
      obtain ⟨hm_rest, hdiff_rest⟩ := List.pairwise_cons.mp hdiff
      let u₀ : Fin 3 → V₀ := fun i ↦ (m i).1; let v₀ : Fin 3 → V₀ := fun i ↦ (m i).2
      let H₁ := subdividePacking H₀ u₀ v₀
      let hs := fun i ↦ Classical.choose_spec (Classical.choose_spec (hedges_m i))
      let φ₁ : ∀ i : Fin 3, twoFactor (B ++ [q + 1]) ≃g H₁ i :=
        fun i ↦ subdivideEdgeIso hq (φ₀ i) (hs i).1 (hs i).2.1 (hs i).2.2
      have hH₁ : IsThreePacking (twoFactor (B ++ [q + 1])) H₁ := subdividePacking_isThreePacking hq
        hH₀ (fun i ↦ let ⟨a, b, hab, hu, hv⟩ := hedges_m i; ⟨φ₀ i, a, b, hab, hu, hv⟩)
        (hnodup m (by simp))
      have hk5₁ : (packingGraph H₁).CliqueFree 5 :=
        subdividePacking_cliqueFree (fun _ _ hij ↦ hH₀.disjoint hij) hk5 fun i ↦ by
          obtain ⟨a, b, hab, hu, hv⟩ := hedges_m i; change (H₀ i).Adj (m i).1 (m i).2
          rw [hu, hv, (φ₀ i).map_rel_iff]
          exact (twoFactorEndIso B q).symm.map_rel_iff.mpr (sum_adj_inr.mpr hab)
      obtain ⟨V, emb₁, H, φ, hH, hk5_out, hemb₁⟩ :=
        extendLastCycleList target k (rest.map fun e i ↦ (Sum.inl (e i).1, Sum.inl (e i).2))
          (by simp [hrest_len]) (by omega) (by omega) hH₁ hk5₁ φ₁
          (fun e' he' ↦ by obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
                           exact (hnodup e (by simp [he])).map
                             (Sum.inl_injective (α := V₀) (β := Unit)))
          (fun e' he' i ↦ by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
            obtain ⟨a', b', ha'b', hp, hr⟩ := hedges e (by simp [he]) i
            exact subdivideEdgeIso_preserves_lastCycle hq (φ₀ i) (hs i).1 (hs i).2.1 (hs i).2.2
              (e i).1 (e i).2 ha'b' hp hr (hm_rest e he i).symm)
          (by rw [List.pairwise_map]; exact hdiff_rest.imp fun {e₁ e₂} h i hsym ↦
                h i (Sym2.map.injective (Sum.inl_injective (α := V₀) (β := Unit)) hsym))
      exact ⟨V, ((⟨Sum.inl, Sum.inl_injective⟩ : V₀ ↪ V₀ ⊕ Unit).trans emb₁),
        H, φ, hH, hk5_out, fun i x ↦ by
          rw [hemb₁ i x]; exact congrArg emb₁ (subdivideEdgeIso_apply_inl hq (φ₀ i)
            (hs i).1 (hs i).2.1 (hs i).2.2 x)⟩

end

private def twoFactorPairSwapIso (m n : ℕ) : twoFactor [m, n] ≃g twoFactor [n, m] where
  toFun := fun | Sum.inl a => Sum.inr (Sum.inl a)
               | Sum.inr (Sum.inl b) => Sum.inl b | Sum.inr (Sum.inr e) => e.elim
  invFun := fun | Sum.inl b => Sum.inr (Sum.inl b)
                | Sum.inr (Sum.inl a) => Sum.inl a | Sum.inr (Sum.inr e) => e.elim
  left_inv := fun | Sum.inl _ => rfl | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr e) => e.elim
  right_inv := fun | Sum.inl _ => rfl | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr e) => e.elim
  map_rel_iff' {u v} := by
    rcases u with a | (b | e) <;> rcases v with a' | (b' | e')
    all_goals first | exact e.elim | exact e'.elim | exact Iff.rfl

private lemma subdivStep {x q : ℕ} (hq : 3 ≤ q) {V : Type*} {H : Fin 3 → SimpleGraph V}
    (hH : IsThreePacking (twoFactor ([x] ++ [q])) H) (hk5 : (packingGraph H).CliqueFree 5)
    (ψ : ∀ i : Fin 3, twoFactor ([x] ++ [q]) ≃g H i) {u v : Fin 3 → V}
    (hlast : ∀ i, ∃ a b : Fin q, (SimpleGraph.cycleGraph q).Adj a b ∧
      u i = ψ i ((twoFactorEndIso [x] q).symm (Sum.inr a)) ∧
      v i = ψ i ((twoFactorEndIso [x] q).symm (Sum.inr b)))
    (hdisj : ([u 0, v 0, u 1, v 1, u 2, v 2] : List V).Nodup) :
    IsThreePacking (twoFactor ([x] ++ [q + 1])) (subdividePacking H u v) ∧
      (packingGraph (subdividePacking H u v)).CliqueFree 5 :=
  ⟨subdividePacking_isThreePacking hq hH (fun i ↦ let ⟨a, b, h⟩ := hlast i; ⟨ψ i, a, b, h⟩) hdisj,
   subdividePacking_cliqueFree (fun _ _ hij ↦ hH.disjoint hij) hk5 fun i ↦ by
     obtain ⟨a, b, hab, hu, hv⟩ := hlast i; rw [hu, hv, (ψ i).map_rel_iff]
     exact (twoFactorEndIso [x] q).symm.map_rel_iff.mpr (sum_adj_inr.mpr hab)⟩

/-- Sequential triangle-subdivision step extending a `K₅`-free packing of `C₃ ∪ C_x` with the
specified triangle vertex embeddings into `K₅`-free packings of `C₄ ∪ C_x`, `C₅ ∪ C_x`, and
`C₆ ∪ C_x`. -/
public theorem extendC3CxToC456 {x : ℕ} {V : Type u} {H : Fin 3 → SimpleGraph V}
    (hH : IsThreePacking (twoFactor [3, x]) H) (hk5 : (packingGraph H).CliqueFree 5)
    (φ : ∀ i : Fin 3, twoFactor [3, x] ≃g H i) (p : Fin 14 → V) (hp : Function.Injective p)
    (h0 : ∀ a : Fin 3, φ 0 (Sum.inl a) = p (![11, 12, 13] a))
    (h1 : ∀ a : Fin 3, φ 1 (Sum.inl a) = p (![1, 11, 10] a))
    (h2 : ∀ a : Fin 3, φ 2 (Sum.inl a) = p (![1, 13, 3] a)) :
    (∃ (V₁ : Type u) (H₁ : Fin 3 → SimpleGraph V₁),
      IsThreePacking (twoFactor [4, x]) H₁ ∧ (packingGraph H₁).CliqueFree 5) ∧
    (∃ (V₂ : Type u) (H₂ : Fin 3 → SimpleGraph V₂),
      IsThreePacking (twoFactor [5, x]) H₂ ∧ (packingGraph H₂).CliqueFree 5) ∧
    (∃ (V₃ : Type u) (H₃ : Fin 3 → SimpleGraph V₃),
      IsThreePacking (twoFactor [6, x]) H₃ ∧ (packingGraph H₃).CliqueFree 5) := by
  have hp2 : ∀ a b c d : Fin 14, s(a, b) ≠ s(c, d) → s(p a, p b) ≠ s(p c, p d) := fun a b c d h he ↦
    h (Sym2.eq_iff.mpr ((Sym2.eq_iff.mp he).imp (fun ⟨h1, h2⟩ ↦ ⟨hp h1, hp h2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨hp h1, hp h2⟩)))
  let ψ₀ : ∀ i : Fin 3, twoFactor ([x] ++ [3]) ≃g H i :=
    fun i ↦ (twoFactorPairSwapIso x 3).trans (φ i)
  have hψ : ∀ i (c : Fin 3), ψ₀ i ((twoFactorEndIso [x] 3).symm (Sum.inr c)) = φ i (Sum.inl c) :=
    fun i c ↦ by rw [twoFactorEndIso_symm_inr_cons, twoFactorEndIso_symm_inr_nil]; rfl
  let u₁ : Fin 3 → V := ![p 11, p 1, p 3]; let v₁ : Fin 3 → V := ![p 12, p 10, p 13]
  have hlast₁ : ∀ i, ∃ a b : Fin 3, (SimpleGraph.cycleGraph 3).Adj a b ∧
      u₁ i = ψ₀ i ((twoFactorEndIso [x] 3).symm (Sum.inr a)) ∧
      v₁ i = ψ₀ i ((twoFactorEndIso [x] 3).symm (Sum.inr b)) := fun i ↦
    ⟨![0, 0, 2] i, ![1, 2, 1] i, by fin_cases i <;> decide,
      by rw [hψ]; fin_cases i <;> simp [u₁, h0, h1, h2],
      by rw [hψ]; fin_cases i <;> simp [v₁, h0, h1, h2]⟩
  obtain ⟨hH₁, hk5₁⟩ := subdivStep (by decide) (hH.congr_left (twoFactorPairSwapIso x 3)) hk5 ψ₀
    hlast₁ (by
      simpa [u₁, v₁] using (by decide : ([11, 12, 1, 10, 3, 13] : List (Fin 14)).Nodup).map hp)
  let hs₁ := fun i ↦ Classical.choose_spec (Classical.choose_spec (hlast₁ i))
  let ψ₁ : ∀ i : Fin 3, twoFactor ([x] ++ [4]) ≃g subdividePacking H u₁ v₁ i :=
    fun i ↦ subdivideEdgeIso (by decide) (ψ₀ i) (hs₁ i).1 (hs₁ i).2.1 (hs₁ i).2.2
  let u₂ : Fin 3 → V ⊕ Unit := ![Sum.inr (), Sum.inl (p 10), Sum.inl (p 1)]
  let v₂ : Fin 3 → V ⊕ Unit := ![Sum.inl (p 12), Sum.inl (p 11), Sum.inl (p 13)]
  have hlast₂ : ∀ i : Fin 3, ∃ c d : Fin 4, (SimpleGraph.cycleGraph 4).Adj c d ∧
      u₂ i = ψ₁ i ((twoFactorEndIso [x] 4).symm (Sum.inr c)) ∧
      v₂ i = ψ₁ i ((twoFactorEndIso [x] 4).symm (Sum.inr d)) := fun i ↦ by
    fin_cases i
    · exact (subdivideEdgeIso_new_edges (by decide) (ψ₀ 0) (hs₁ 0).1 (hs₁ 0).2.1 (hs₁ 0).2.2).2
    · exact subdivideEdgeIso_preserves_lastCycle (by decide) (ψ₀ 1) (hs₁ 1).1 (hs₁ 1).2.1
        (hs₁ 1).2.2 (p 10) (p 11) (by decide : (SimpleGraph.cycleGraph 3).Adj 2 1)
        (by simp [hψ, h1]) (by simp [hψ, h1]) (hp2 10 11 1 10 (by decide))
    · exact subdivideEdgeIso_preserves_lastCycle (by decide) (ψ₀ 2) (hs₁ 2).1 (hs₁ 2).2.1
        (hs₁ 2).2.2 (p 1) (p 13) (by decide : (SimpleGraph.cycleGraph 3).Adj 0 1)
        (by simp [hψ, h2]) (by simp [hψ, h2]) (hp2 1 13 3 13 (by decide))
  obtain ⟨hH₂, hk5₂⟩ := subdivStep (by decide) hH₁ hk5₁ ψ₁ hlast₂ (by
    simpa [u₂, v₂, List.nodup_cons] using ((by
      decide : ([12, 10, 11, 1, 13] : List (Fin 14)).Nodup).map hp).map
      (Sum.inl_injective (α := V) (β := Unit)))
  let hs₂ := fun i ↦ Classical.choose_spec (Classical.choose_spec (hlast₂ i))
  let ψ₂ : ∀ i : Fin 3, twoFactor ([x] ++ [5]) ≃g subdividePacking _ u₂ v₂ i :=
    fun i ↦ subdivideEdgeIso (by decide) (ψ₁ i) (hs₂ i).1 (hs₂ i).2.1 (hs₂ i).2.2
  let u₃ : Fin 3 → (V ⊕ Unit) ⊕ Unit :=
    ![Sum.inl (Sum.inl (p 12)), Sum.inl (Sum.inl (p 10)), Sum.inl (Sum.inl (p 1))]
  let v₃ : Fin 3 → (V ⊕ Unit) ⊕ Unit :=
    ![Sum.inl (Sum.inl (p 13)), Sum.inr (), Sum.inl (Sum.inl (p 3))]
  have hlast₃ : ∀ i : Fin 3, ∃ c d : Fin 5, (SimpleGraph.cycleGraph 5).Adj c d ∧
      u₃ i = ψ₂ i ((twoFactorEndIso [x] 5).symm (Sum.inr c)) ∧
      v₃ i = ψ₂ i ((twoFactorEndIso [x] 5).symm (Sum.inr d)) := fun i ↦ by
    fin_cases i
    · obtain ⟨_, _, hcd, hc, hd⟩ := subdivideEdgeIso_preserves_lastCycle (by decide) (ψ₀ 0)
        (hs₁ 0).1 (hs₁ 0).2.1 (hs₁ 0).2.2 (p 12) (p 13)
        (by decide : (SimpleGraph.cycleGraph 3).Adj 1 2)
        (by simp [hψ, h0]) (by simp [hψ, h0]) (hp2 12 13 11 12 (by decide))
      exact subdivideEdgeIso_preserves_lastCycle (by decide) (ψ₁ 0) (hs₂ 0).1 (hs₂ 0).2.1
        (hs₂ 0).2.2 (Sum.inl (p 12)) (Sum.inl (p 13)) hcd hc hd (by simp [u₂, v₂])
    · exact (subdivideEdgeIso_new_edges (by decide) (ψ₁ 1) (hs₂ 1).1 (hs₂ 1).2.1 (hs₂ 1).2.2).1
    · obtain ⟨_, _, hcd, hc, hd⟩ := subdivideEdgeIso_preserves_lastCycle (by decide) (ψ₀ 2)
        (hs₁ 2).1 (hs₁ 2).2.1 (hs₁ 2).2.2 (p 1) (p 3)
        (by decide : (SimpleGraph.cycleGraph 3).Adj 0 2)
        (by simp [hψ, h2]) (by simp [hψ, h2]) (hp2 1 3 3 13 (by decide))
      exact subdivideEdgeIso_preserves_lastCycle (by decide) (ψ₁ 2) (hs₂ 2).1 (hs₂ 2).2.1
        (hs₂ 2).2.2 (Sum.inl (p 1)) (Sum.inl (p 3)) hcd hc hd fun he ↦
          hp2 1 3 1 13 (by decide)
            (Sym2.map.injective (Sum.inl_injective (α := V) (β := Unit)) he)
  obtain ⟨hH₃, hk5₃⟩ := subdivStep (by decide) hH₂ hk5₂ ψ₂ hlast₃ (by
    simpa [u₃, v₃, List.nodup_cons] using (((by
      decide : ([12, 13, 10, 1, 3] : List (Fin 14)).Nodup).map hp).map
      (Sum.inl_injective (α := V) (β := Unit))).map
      (Sum.inl_injective (α := V ⊕ Unit) (β := Unit)))
  exact ⟨⟨V ⊕ Unit, _, hH₁.congr_left (twoFactorPairSwapIso 4 x), hk5₁⟩,
    ⟨(V ⊕ Unit) ⊕ Unit, _, hH₂.congr_left (twoFactorPairSwapIso 5 x), hk5₂⟩,
    ⟨((V ⊕ Unit) ⊕ Unit) ⊕ Unit, _, hH₃.congr_left (twoFactorPairSwapIso 6 x), hk5₃⟩⟩

end EdgeSubdivision

end Papers.arxiv_2403_11721
