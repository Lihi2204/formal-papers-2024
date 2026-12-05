module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.SimplyLacedSupernovaTables
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import Mathlib.Data.Multiset.Sort

/-!
# ADE Dynkin Grounding, Non-Dynkin Supernova Counts, and Table 4 (§4)

This module formalizes the concluding classification and enumeration results of §4
(`counting.tex:1324–1372`) of Philip Boalch, *Counting the fission trees and nonabelian Hodge
graphs (untwisted case)* (`arXiv:2410.23358v3`):

1. **ADE Dynkin grounding (`dynkinFissionGraph`, `FissionGraph.IsADEDynkin`,
   `isADEDynkin_iff_of_iso`, `card_adeDynkin_fissionGraphClass`)**: defines the `FissionGraph`
   of any simply-laced `TauCeti.DynkinType` from its Cartan matrix, identifies the valid
   simply-laced ADE diagrams ($A_n, D_n, E_6, E_7, E_8$) inside `StarSupernovaData n`, and proves
   that the number of isomorphism classes of $n$-node ADE Dynkin graphs equals `adeDynkinCount n`.
2. **Non-Dynkin simply-laced supernova enumeration (`card_nonDynkin_supernovaClass`)**: proves
   that every $n$-node ADE Dynkin graph ($n \ge 2$) is a simply-laced supernova graph and that the
   number of isomorphism classes of non-Dynkin simply-laced supernova graphs with $n$ nodes equals
   `nonDynkinSupernovaCount n = sigma 1 n - adeDynkinCount n`.
3. **Table 4 and Figure 10 (`table4_simply_laced_supernovas`,
   `nonDynkinSupernova_three_to_five_sum`)**: verifies all entries of Table 4 for $2 \le n \le 10$
   and the $1 + 4 + 12 = 17$ non-Dynkin simple supernova graphs on $3, 4$, or $5$ nodes.
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-- Simply-laced Dynkin diagram associated to a `TauCeti.DynkinType`, viewed as a `FissionGraph`
on `Fin t.rank` whose off-diagonal edge multiplicities are `-t.cartanMatrix i j`
(`counting.tex:1329–1332`). -/
def dynkinFissionGraph (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) : FissionGraph where
  V := Fin t.rank
  finiteV := inferInstance
  mult i j := if i = j then 0 else (- t.cartanMatrix i j).toNat
  symm i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have hsymm : t.cartanMatrix i j = t.cartanMatrix j i :=
        (ht.isSymm_cartanMatrix.apply i j).symm
      simp [hij, hji, hsymm]
  loopless i := by simp

/-- A `FissionGraph` is an ADE Dynkin graph if it is isomorphic to `dynkinFissionGraph t ht`
for some valid simply-laced `TauCeti.DynkinType` (`A_n` for `n ≥ 1`, `D_n` for `n ≥ 4`, or
`E_6, E_7, E_8`; `counting.tex:1330–1332`). -/
def FissionGraph.IsADEDynkin (G : FissionGraph) : Prop :=
  ∃ (t : TauCeti.DynkinType) (ht : t.Valid ∧ t.IsSimplyLaced),
    Nonempty (G.Iso (dynkinFissionGraph t ht.2))

/-- Isomorphism invariance of `FissionGraph.IsADEDynkin`. -/
theorem isADEDynkin_iff_of_iso {G₁ G₂ : FissionGraph} (e : G₁.Iso G₂) :
    G₁.IsADEDynkin ↔ G₂.IsADEDynkin :=
  ⟨fun ⟨t, ht, ⟨e₁⟩⟩ ↦ ⟨t, ht, ⟨e.symm.trans e₁⟩⟩,
   fun ⟨t, ht, ⟨e₂⟩⟩ ↦ ⟨t, ht, ⟨e.trans e₂⟩⟩⟩

private theorem posListOfSorted_congr {s₁ s₂ : List ℕ} (h : s₁ = s₂)
    (hx₁ : ∀ x ∈ s₁, 0 < x) (hx₂ : ∀ x ∈ s₂, 0 < x) :
    posListOfSorted s₁ hx₁ = posListOfSorted s₂ hx₂ := by
  subst h; rfl

private def dynkinDPartition {n : ℕ} (hn : 4 ≤ n) :
    {P : (n - 1).Partition // 3 ≤ P.parts.card} :=
  let M : Multiset ℕ := ([1, 1, n - 3] : List ℕ)
  have hsum : M.sum = n - 1 := by simp [M]; omega
  let P : (n - 1).Partition := Nat.Partition.ofSums (n - 1) M hsum
  have hparts : P.parts = M := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro x hx
    simp [M] at hx
    omega
  ⟨P, by rw [hparts]; simp [M]⟩

private theorem dynkinDPartition_parts {n : ℕ} (hn : 4 ≤ n) :
    (dynkinDPartition hn).1.parts = (([1, 1, n - 3] : List ℕ) : Multiset ℕ) := by
  dsimp only [dynkinDPartition]
  rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  intro x hx
  simp at hx
  omega

private theorem partitionPosList_dynkinD {n : ℕ} (hn : 4 ≤ n) :
    partitionPosList (dynkinDPartition hn).1 = [1, 1, ⟨n - 3, by omega⟩] := by
  have hsort : (dynkinDPartition hn).1.parts.sort (· ≤ ·) = [1, 1, n - 3] := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by simp; omega) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, dynkinDPartition_parts hn]
  rw [partitionPosList_def, posListOfSorted_congr hsort _
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)]
  rfl

private def dynkinEPartition {n : ℕ} (hn : 6 ≤ n) :
    {P : (n - 1).Partition // 3 ≤ P.parts.card} :=
  let M : Multiset ℕ := ([1, 2, n - 4] : List ℕ)
  have hsum : M.sum = n - 1 := by simp [M]; omega
  let P : (n - 1).Partition := Nat.Partition.ofSums (n - 1) M hsum
  have hparts : P.parts = M := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro x hx
    simp [M] at hx
    omega
  ⟨P, by rw [hparts]; simp [M]⟩

private theorem dynkinEPartition_parts {n : ℕ} (hn : 6 ≤ n) :
    (dynkinEPartition hn).1.parts = (([1, 2, n - 4] : List ℕ) : Multiset ℕ) := by
  dsimp only [dynkinEPartition]
  rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  intro x hx
  simp at hx
  omega

private theorem partitionPosList_dynkinE {n : ℕ} (hn : 6 ≤ n) :
    partitionPosList (dynkinEPartition hn).1 = [1, 2, ⟨n - 4, by omega⟩] := by
  have hsort : (dynkinEPartition hn).1.parts.sort (· ≤ ·) = [1, 2, n - 4] := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by simp; omega) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, dynkinEPartition_parts hn]
  rw [partitionPosList_def, posListOfSorted_congr hsort _
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)]
  rfl

private theorem dynkinDPartition_ne_dynkinEPartition {n : ℕ} (hn4 : 4 ≤ n) (hn6 : 6 ≤ n) :
    dynkinDPartition hn4 ≠ dynkinEPartition hn6 := by
  intro heq
  have hp : Multiset.count 1 (dynkinDPartition hn4).1.parts =
      Multiset.count 1 (dynkinEPartition hn6).1.parts :=
    congrArg (fun x : {P : (n - 1).Partition // 3 ≤ P.parts.card} ↦
      Multiset.count 1 x.1.parts) heq
  rw [dynkinDPartition_parts hn4, dynkinEPartition_parts hn6] at hp
  have hne3 : n - 3 ≠ 1 := by omega
  have hne4 : n - 4 ≠ 1 := by omega
  simp [hne3, hne4] at hp

private def dynkinAIso (n : ℕ) :
    (dynkinFissionGraph (.A n) (TauCeti.DynkinType.isSimplyLaced_A n)).Iso
      (starSupernovaDataToFissionGraph (none : StarSupernovaData n)) where
  equiv := Equiv.refl (Fin n)
  mult_comm (i j : Fin n) := by
    change (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) =
      if i = j then 0 else (- (TauCeti.DynkinType.A n).cartanMatrix i j).toNat
    rw [TauCeti.DynkinType.cartanMatrix_A]
    dsimp only [CartanMatrix.A, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      split_ifs <;> rfl

private theorem dynkinD_mult {n : ℕ} (hn : 4 ≤ n) (a b : Fin n) :
    (dynkinFissionGraph (.D n) (TauCeti.DynkinType.isSimplyLaced_D n)).mult a b =
      if (a.val + 1 = b.val ∧ b.val + 2 < n) ∨
         (b.val + 1 = a.val ∧ a.val + 2 < n) ∨
         (a.val + 3 = n ∧ (b.val + 2 = n ∨ b.val + 1 = n)) ∨
         (b.val + 3 = n ∧ (a.val + 2 = n ∨ a.val + 1 = n))
      then 1 else 0 := by
  change (if a = b then 0 else (- (TauCeti.DynkinType.D n).cartanMatrix a b).toNat) = _
  rw [TauCeti.DynkinType.cartanMatrix_D]
  dsimp only [CartanMatrix.D, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    split_ifs with h
    · omega
    · rfl
  · simp only [hab, show ¬ (n ≤ 2) by omega, ↓reduceIte]
    split_ifs <;> omega

private theorem starMult_inl_inl (L : List ℕ+) :
    starMultOfLengths L (Sum.inl ()) (Sum.inl ()) = 0 := by
  rw [starMultOfLengths_def]; rfl

private theorem starMult_inl_inr (L : List ℕ+) (j : Fin L.length) (m : Fin (L[j] : ℕ)) :
    starMultOfLengths L (Sum.inl ()) (Sum.inr ⟨j, m⟩) = if m.val = 0 then 1 else 0 := by
  rw [starMultOfLengths_def]; rfl

private theorem starMult_inr_inl (L : List ℕ+) (j : Fin L.length) (m : Fin (L[j] : ℕ)) :
    starMultOfLengths L (Sum.inr ⟨j, m⟩) (Sum.inl ()) = if m.val = 0 then 1 else 0 := by
  rw [starMultOfLengths_def]; rfl

private theorem starMult_inr_inr (L : List ℕ+) (j₁ j₂ : Fin L.length)
    (m₁ : Fin (L[j₁] : ℕ)) (m₂ : Fin (L[j₂] : ℕ)) :
    starMultOfLengths L (Sum.inr ⟨j₁, m₁⟩) (Sum.inr ⟨j₂, m₂⟩) =
      if j₁.val = j₂.val ∧ (m₁.val + 1 = m₂.val ∨ m₂.val + 1 = m₁.val) then 1 else 0 := by
  rw [starMultOfLengths_def, Sum.elim_inr, Sum.elim_inr]
  simp only [Fin.ext_iff]

private theorem ite_one_zero_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℕ) else 0) = if q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q
  · rw [ite_eq_left hp, ite_eq_left hq]
  · exact absurd (h.mp hp) hq
  · exact absurd (h.mpr hq) hp
  · rw [ite_eq_right hp, ite_eq_right hq]

private theorem ite_one_zero_false {p : Prop} [Decidable p] (h : ¬ p) :
    (if p then (1 : ℕ) else 0) = 0 := ite_eq_right h

private noncomputable def dynkinDIso {n : ℕ} (hn : 4 ≤ n) :
    (dynkinFissionGraph (.D n) (TauCeti.DynkinType.isSimplyLaced_D n)).Iso
      (starSupernovaDataToFissionGraph (some (dynkinDPartition hn))) := by
  let LD : List ℕ+ := [1, 1, ⟨n - 3, by omega⟩]
  have hIsoList : (starFissionGraphOfLengths LD).Iso
      (starSupernovaDataToFissionGraph (some (dynkinDPartition hn))) :=
    (congrArg starFissionGraphOfLengths (partitionPosList_dynkinD hn).symm) ▸
      FissionGraph.Iso.refl _
  let toD : (Unit ⊕ Σ j : Fin LD.length, Fin (LD[j] : ℕ)) → Fin n
    | Sum.inl () => ⟨n - 3, by omega⟩
    | Sum.inr ⟨⟨0, _⟩, _⟩ => ⟨n - 2, by omega⟩
    | Sum.inr ⟨⟨1, _⟩, _⟩ => ⟨n - 1, by omega⟩
    | Sum.inr ⟨⟨2, _⟩, r⟩ => ⟨n - 4 - r.val, by omega⟩
    | Sum.inr ⟨⟨k + 3, hk⟩, _⟩ => absurd hk (by change ¬ k + 3 < 3; omega)
  let ofD : Fin n → (Unit ⊕ Σ j : Fin LD.length, Fin (LD[j] : ℕ)) := fun i ↦
    if _ : i.val = n - 1 then
      Sum.inr ⟨⟨1, by change 1 < 3; omega⟩, ⟨0, by change 0 < 1; omega⟩⟩
    else if _ : i.val = n - 2 then
      Sum.inr ⟨⟨0, by change 0 < 3; omega⟩, ⟨0, by change 0 < 1; omega⟩⟩
    else if _ : i.val = n - 3 then
      Sum.inl ()
    else
      Sum.inr ⟨⟨2, by change 2 < 3; omega⟩, ⟨n - 4 - i.val, by
        change n - 4 - i.val < n - 3
        have := i.isLt; omega⟩⟩
  let eqv : (starFissionGraphOfLengths LD).V ≃ Fin n :=
    { toFun := toD
      invFun := ofD
      left_inv := fun x ↦ by
        rcases x with ⟨⟨⟩⟩ | ⟨⟨j, hj⟩, ⟨r, hr⟩⟩
        · dsimp only [toD, ofD]
          have h1 : n - 3 ≠ n - 1 := by omega
          have h2 : n - 3 ≠ n - 2 := by omega
          simp only [h1, h2, ↓reduceDIte]; rfl
        · rcases j with _ | _ | _ | k
          · have hr0 : r = 0 := by change r < 1 at hr; omega
            subst hr0
            dsimp only [toD, ofD]
            have h1 : n - 2 ≠ n - 1 := by omega
            simp only [h1, ↓reduceDIte]; rfl
          · have hr0 : r = 0 := by change r < 1 at hr; omega
            subst hr0
            dsimp only [toD, ofD]
            simp only [↓reduceDIte]; rfl
          · have hr_lt : r < n - 3 := hr
            dsimp only [toD, ofD]
            have h1 : n - 4 - r ≠ n - 1 := by omega
            have h2 : n - 4 - r ≠ n - 2 := by omega
            have h3 : n - 4 - r ≠ n - 3 := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
            congr 1; congr 1
            exact Fin.ext (by dsimp only; omega)
          · exact absurd hj (by change ¬ k + 3 < 3; omega)
      right_inv := fun i ↦ by
        dsimp only [ofD]
        split_ifs with h1 h2 h3
        · exact Fin.ext h1.symm
        · exact Fin.ext h2.symm
        · exact Fin.ext h3.symm
        · have hi := i.isLt
          exact Fin.ext (by dsimp only [toD]; omega) }
  have hofD_1 : ∀ x : Fin n, x.val = n - 1 →
      ofD x = Sum.inr ⟨⟨1, by change 1 < 3; omega⟩, ⟨0, by change 0 < 1; omega⟩⟩ :=
    fun x hx ↦ dite_eq_left hx
  have hofD_2 : ∀ x : Fin n, x.val = n - 2 →
      ofD x = Sum.inr ⟨⟨0, by change 0 < 3; omega⟩, ⟨0, by change 0 < 1; omega⟩⟩ :=
    fun x hx ↦ by dsimp only [ofD]; rw [dite_eq_right (by omega), dite_eq_left hx]
  have hofD_3 : ∀ x : Fin n, x.val = n - 3 → ofD x = Sum.inl () :=
    fun x hx ↦ by
      dsimp only [ofD]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hx]
  have hofD_4 : ∀ x : Fin n, x.val + 4 ≤ n →
      ofD x = Sum.inr ⟨⟨2, by change 2 < 3; omega⟩, ⟨n - 4 - x.val, by
        change n - 4 - x.val < n - 3; have := x.isLt; omega⟩⟩ :=
    fun x hx ↦ by
      dsimp only [ofD]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have hD_adj : ∀ a b : Fin n,
      (if (a.val + 1 = b.val ∧ b.val + 2 < n) ∨
          (b.val + 1 = a.val ∧ a.val + 2 < n) ∨
          (a.val + 3 = n ∧ (b.val + 2 = n ∨ b.val + 1 = n)) ∨
          (b.val + 3 = n ∧ (a.val + 2 = n ∨ a.val + 1 = n))
       then 1 else 0) = starMultOfLengths LD (ofD a) (ofD b) := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    rcases (by omega : a.val = n - 1 ∨ a.val = n - 2 ∨ a.val = n - 3 ∨ a.val + 4 ≤ n) with
      ha1 | ha2 | ha3 | ha4 <;>
    rcases (by omega : b.val = n - 1 ∨ b.val = n - 2 ∨ b.val = n - 3 ∨ b.val + 4 ≤ n) with
      hb1 | hb2 | hb3 | hb4 <;>
    (first | rw [hofD_1 a ha1] | rw [hofD_2 a ha2] | rw [hofD_3 a ha3] | rw [hofD_4 a ha4]) <;>
    (first | rw [hofD_1 b hb1] | rw [hofD_2 b hb2] | rw [hofD_3 b hb3] | rw [hofD_4 b hb4]) <;>
    (first | rw [starMult_inl_inl] | rw [starMult_inl_inr] | rw [starMult_inr_inl] |
      rw [starMult_inr_inr]) <;>
    (first
      | exact ite_one_zero_false (by omega)
      | (refine ite_one_zero_congr ?_; dsimp only; omega))
  have e0 : (starFissionGraphOfLengths LD).Iso
      (dynkinFissionGraph (.D n) (TauCeti.DynkinType.isSimplyLaced_D n)) :=
    { equiv := eqv
      mult_comm := fun u v ↦ by
        change (dynkinFissionGraph (.D n) _).mult (eqv u) (eqv v) = starMultOfLengths LD u v
        rw [dynkinD_mult hn, hD_adj (eqv u) (eqv v)]
        change starMultOfLengths LD (eqv.symm (eqv u)) (eqv.symm (eqv v)) =
          starMultOfLengths LD u v
        rw [eqv.symm_apply_apply, eqv.symm_apply_apply] }
  exact e0.symm.trans hIsoList

private theorem cartanE_mult {m : ℕ} (a b : Fin m) :
    (if a = b then 0 else (- CartanMatrix.E m a b).toNat) =
      if (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
         (a.val = 1 ∧ b.val = 3) ∨ (b.val = 1 ∧ a.val = 3) ∨
         (2 ≤ a.val ∧ a.val + 1 = b.val) ∨ (2 ≤ b.val ∧ b.val + 1 = a.val)
      then 1 else 0 := by
  dsimp only [CartanMatrix.E, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    split_ifs with h
    · omega
    · rfl
  · simp only [hab, ↓reduceIte]
    split_ifs <;> omega

private noncomputable def cartanEIsoStar {m : ℕ} (hm : 6 ≤ m) (G : FissionGraph)
    (eV : G.V ≃ Fin m)
    (hmult : ∀ a b : Fin m,
      G.mult (eV.symm a) (eV.symm b) =
        if a = b then 0 else (- CartanMatrix.E m a b).toNat) :
    G.Iso (starSupernovaDataToFissionGraph (some (dynkinEPartition hm))) := by
  let LE : List ℕ+ := [1, 2, ⟨m - 4, by omega⟩]
  have hIsoList : (starFissionGraphOfLengths LE).Iso
      (starSupernovaDataToFissionGraph (some (dynkinEPartition hm))) :=
    (congrArg starFissionGraphOfLengths (partitionPosList_dynkinE hm).symm) ▸
      FissionGraph.Iso.refl _
  let toE : (Unit ⊕ Σ j : Fin LE.length, Fin (LE[j] : ℕ)) → Fin m
    | Sum.inl () => ⟨3, by omega⟩
    | Sum.inr ⟨⟨0, _⟩, _⟩ => ⟨1, by omega⟩
    | Sum.inr ⟨⟨1, _⟩, ⟨0, _⟩⟩ => ⟨2, by omega⟩
    | Sum.inr ⟨⟨1, _⟩, ⟨_ + 1, _⟩⟩ => ⟨0, by omega⟩
    | Sum.inr ⟨⟨2, _⟩, r⟩ => ⟨r.val + 4, by
        have hr := r.isLt; change r.val < m - 4 at hr; omega⟩
    | Sum.inr ⟨⟨k + 3, hk⟩, _⟩ => absurd hk (by change ¬ k + 3 < 3; omega)
  let ofE : Fin m → (Unit ⊕ Σ j : Fin LE.length, Fin (LE[j] : ℕ)) := fun i ↦
    if _ : i.val = 0 then
      Sum.inr ⟨⟨1, by change 1 < 3; omega⟩, ⟨1, by change 1 < 2; omega⟩⟩
    else if _ : i.val = 1 then
      Sum.inr ⟨⟨0, by change 0 < 3; omega⟩, ⟨0, by change 0 < 1; omega⟩⟩
    else if _ : i.val = 2 then
      Sum.inr ⟨⟨1, by change 1 < 3; omega⟩, ⟨0, by change 0 < 2; omega⟩⟩
    else if _ : i.val = 3 then
      Sum.inl ()
    else
      Sum.inr ⟨⟨2, by change 2 < 3; omega⟩, ⟨i.val - 4, by
        change i.val - 4 < m - 4
        have := i.isLt; omega⟩⟩
  let eqvFin : (starFissionGraphOfLengths LE).V ≃ Fin m :=
    { toFun := toE
      invFun := ofE
      left_inv := fun x ↦ by
        rcases x with ⟨⟨⟩⟩ | ⟨⟨j, hj⟩, ⟨r, hr⟩⟩
        · rfl
        · rcases j with _ | _ | _ | k
          · have hr0 : r = 0 := by change r < 1 at hr; omega
            subst hr0; rfl
          · change r < 2 at hr
            rcases r with _ | r'
            · rfl
            · have hr'0 : r' = 0 := by omega
              subst hr'0; rfl
          · have hr_lt : r < m - 4 := hr
            dsimp only [toE, ofE]
            have h0 : r + 4 ≠ 0 := by omega
            have h1 : r + 4 ≠ 1 := by omega
            have h2 : r + 4 ≠ 2 := by omega
            have h3 : r + 4 ≠ 3 := by omega
            simp only [h0, h1, h2, h3, ↓reduceDIte]
            rfl
          · exact absurd hj (by change ¬ k + 3 < 3; omega)
      right_inv := fun i ↦ by
        dsimp only [ofE]
        split_ifs with h0 h1 h2 h3
        · exact Fin.ext h0.symm
        · exact Fin.ext h1.symm
        · exact Fin.ext h2.symm
        · exact Fin.ext h3.symm
        · exact Fin.ext (by dsimp only [toE]; omega) }
  have hofE_0 : ∀ x : Fin m, x.val = 0 →
      ofE x = Sum.inr ⟨⟨1, by change 1 < 3; omega⟩, ⟨1, by change 1 < 2; omega⟩⟩ :=
    fun x hx ↦ dite_eq_left hx
  have hofE_1 : ∀ x : Fin m, x.val = 1 →
      ofE x = Sum.inr ⟨⟨0, by change 0 < 3; omega⟩, ⟨0, by change 0 < 1; omega⟩⟩ :=
    fun x hx ↦ by dsimp only [ofE]; rw [dite_eq_right (by omega), dite_eq_left hx]
  have hofE_2 : ∀ x : Fin m, x.val = 2 →
      ofE x = Sum.inr ⟨⟨1, by change 1 < 3; omega⟩, ⟨0, by change 0 < 2; omega⟩⟩ :=
    fun x hx ↦ by
      dsimp only [ofE]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hx]
  have hofE_3 : ∀ x : Fin m, x.val = 3 → ofE x = Sum.inl () :=
    fun x hx ↦ by
      dsimp only [ofE]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left hx]
  have hofE_4 : ∀ x : Fin m, 4 ≤ x.val →
      ofE x = Sum.inr ⟨⟨2, by change 2 < 3; omega⟩, ⟨x.val - 4, by
        change x.val - 4 < m - 4; have := x.isLt; omega⟩⟩ :=
    fun x hx ↦ by
      dsimp only [ofE]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
  have hE_adj : ∀ a b : Fin m,
      (if (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
          (a.val = 1 ∧ b.val = 3) ∨ (b.val = 1 ∧ a.val = 3) ∨
          (2 ≤ a.val ∧ a.val + 1 = b.val) ∨ (2 ≤ b.val ∧ b.val + 1 = a.val)
       then 1 else 0) = starMultOfLengths LE (ofE a) (ofE b) := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ 4 ≤ a.val) with
      ha0 | ha1 | ha2 | ha3 | ha4 <;>
    rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ 4 ≤ b.val) with
      hb0 | hb1 | hb2 | hb3 | hb4 <;>
    (first | rw [hofE_0 a ha0] | rw [hofE_1 a ha1] | rw [hofE_2 a ha2] |
      rw [hofE_3 a ha3] | rw [hofE_4 a ha4]) <;>
    (first | rw [hofE_0 b hb0] | rw [hofE_1 b hb1] | rw [hofE_2 b hb2] |
      rw [hofE_3 b hb3] | rw [hofE_4 b hb4]) <;>
    (first | rw [starMult_inl_inl] | rw [starMult_inl_inr] | rw [starMult_inr_inl] |
      rw [starMult_inr_inr]) <;>
    (first
      | exact ite_one_zero_false (by omega)
      | (refine ite_one_zero_congr ?_; dsimp only; omega))
  have e0 : (starFissionGraphOfLengths LE).Iso G :=
    { equiv := eqvFin.trans eV.symm
      mult_comm := fun u v ↦ by
        change G.mult (eV.symm (eqvFin u)) (eV.symm (eqvFin v)) = starMultOfLengths LE u v
        rw [hmult (eqvFin u) (eqvFin v), cartanE_mult, hE_adj (eqvFin u) (eqvFin v)]
        change starMultOfLengths LE (eqvFin.symm (eqvFin u)) (eqvFin.symm (eqvFin v)) =
          starMultOfLengths LE u v
        rw [eqvFin.symm_apply_apply, eqvFin.symm_apply_apply] }
  exact e0.symm.trans hIsoList

private def adeStarList (n : ℕ) : List (StarSupernovaData n) :=
  if hn4 : 4 ≤ n then
    if hn6 : 6 ≤ n ∧ n ≤ 8 then
      [none, some (dynkinDPartition hn4), some (dynkinEPartition hn6.1)]
    else
      [none, some (dynkinDPartition hn4)]
  else
    [none]

/-- Number of simply-laced ADE Dynkin diagrams with $n$ nodes: $1$ ($A_n$) for $1 \le n \le 3$,
$2$ ($A_n, D_n$) for $n \in \{4, 5\}$ or $n \ge 9$, and $3$ ($A_n, D_n, E_n$) for
$6 \le n \le 8$ (`counting.tex:1330–1332`). -/
def adeDynkinCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | _ + 9 => 2

private theorem length_adeStarList {n : ℕ} (hn : 2 ≤ n) :
    (adeStarList n).length = adeDynkinCount n := by
  dsimp only [adeStarList]
  split_ifs with hn4 hn6
  · rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8) with rfl | rfl | rfl <;> rfl
  · rcases (by omega : n = 4 ∨ n = 5 ∨ 9 ≤ n) with rfl | rfl | hn9
    · rfl
    · rfl
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩; rfl
  · rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;> rfl

private theorem nodup_adeStarList (n : ℕ) : (adeStarList n).Nodup := by
  dsimp only [adeStarList]
  split_ifs with hn4 hn6
  · have hne : (some (dynkinDPartition hn4) : StarSupernovaData n) ≠
        some (dynkinEPartition hn6.1) :=
      fun h ↦ dynkinDPartition_ne_dynkinEPartition hn4 hn6.1 (Option.some.inj h)
    simp [hne]
  · simp
  · simp

private theorem isADEDynkin_iff_exists_adeStarList {n : ℕ} (hn : 2 ≤ n)
    (G : FissionGraph) (hV : Nat.card G.V = n) :
    G.IsADEDynkin ↔
      ∃ d ∈ adeStarList n, Nonempty (G.Iso (starSupernovaDataToFissionGraph d)) := by
  constructor
  · rintro ⟨t, ⟨hval, hsl⟩, ⟨e⟩⟩
    have hrank : t.rank = n := by
      have hc := Nat.card_congr e.equiv
      change Nat.card G.V = Nat.card (Fin t.rank) at hc
      rw [hV, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
      exact hc.symm
    cases t with
    | A m =>
      change m = n at hrank; subst hrank
      refine ⟨none, ?_, ⟨e.trans (dynkinAIso _)⟩⟩
      dsimp only [adeStarList]; split_ifs <;> simp
    | B m => exact absurd hsl (TauCeti.DynkinType.not_isSimplyLaced_B m)
    | C m => exact absurd hsl (TauCeti.DynkinType.not_isSimplyLaced_C m)
    | D m =>
      change m = n at hrank; subst hrank
      have hm4 : 4 ≤ m := TauCeti.DynkinType.valid_D.mp hval
      refine ⟨some (dynkinDPartition hm4), ?_, ⟨e.trans (dynkinDIso hm4)⟩⟩
      dsimp only [adeStarList]
      split_ifs <;> simp_all
    | E6 =>
      change 6 = n at hrank; subst hrank
      have h6 : 6 ≤ 6 := le_rfl
      have eE6 := cartanEIsoStar h6 (dynkinFissionGraph .E6 hsl) (Equiv.refl (Fin 6)) fun a b ↦ by
        change (if a = b then 0 else (- TauCeti.DynkinType.E6.cartanMatrix a b).toNat) = _
        rw [TauCeti.DynkinType.cartanMatrix_E6]
      refine ⟨some (dynkinEPartition h6), ?_, ⟨e.trans eE6⟩⟩
      dsimp only [adeStarList]
      split_ifs with h4 h68
      · simp
      · exact absurd ⟨by omega, by omega⟩ h68
      · exact absurd (by omega) h4
    | E7 =>
      change 7 = n at hrank; subst hrank
      have h7 : 6 ≤ 7 := by omega
      have eE7 := cartanEIsoStar h7 (dynkinFissionGraph .E7 hsl) (Equiv.refl (Fin 7)) fun a b ↦ by
        change (if a = b then 0 else (- TauCeti.DynkinType.E7.cartanMatrix a b).toNat) = _
        rw [TauCeti.DynkinType.cartanMatrix_E7]
      refine ⟨some (dynkinEPartition h7), ?_, ⟨e.trans eE7⟩⟩
      dsimp only [adeStarList]
      split_ifs with h4 h68
      · simp
      · exact absurd ⟨by omega, by omega⟩ h68
      · exact absurd (by omega) h4
    | E8 =>
      change 8 = n at hrank; subst hrank
      have h8 : 6 ≤ 8 := by omega
      have eE8 := cartanEIsoStar h8 (dynkinFissionGraph .E8 hsl) (Equiv.refl (Fin 8)) fun a b ↦ by
        change (if a = b then 0 else (- TauCeti.DynkinType.E8.cartanMatrix a b).toNat) = _
        rw [TauCeti.DynkinType.cartanMatrix_E8]
      refine ⟨some (dynkinEPartition h8), ?_, ⟨e.trans eE8⟩⟩
      dsimp only [adeStarList]
      split_ifs with h4 h68
      · simp
      · exact absurd ⟨by omega, by omega⟩ h68
      · exact absurd (by omega) h4
    | F4 => exact absurd hsl TauCeti.DynkinType.not_isSimplyLaced_F4
    | G2 => exact absurd hsl TauCeti.DynkinType.not_isSimplyLaced_G2
  · rintro ⟨d, hd, ⟨e⟩⟩
    dsimp only [adeStarList] at hd
    split_ifs at hd with hn4 hn6
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨.A n, ⟨TauCeti.DynkinType.valid_A.mpr (by omega),
          TauCeti.DynkinType.isSimplyLaced_A n⟩, ⟨e.trans (dynkinAIso n).symm⟩⟩
      · exact ⟨.D n, ⟨TauCeti.DynkinType.valid_D.mpr hn4,
          TauCeti.DynkinType.isSimplyLaced_D n⟩, ⟨e.trans (dynkinDIso hn4).symm⟩⟩
      · rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8) with rfl | rfl | rfl
        · have eE6 := cartanEIsoStar hn6.1
            (dynkinFissionGraph .E6 TauCeti.DynkinType.isSimplyLaced_E6)
            (Equiv.refl (Fin 6)) fun a b ↦ by
              change (if a = b then 0 else (- TauCeti.DynkinType.E6.cartanMatrix a b).toNat) = _
              rw [TauCeti.DynkinType.cartanMatrix_E6]
          exact ⟨.E6, ⟨TauCeti.DynkinType.valid_E6, TauCeti.DynkinType.isSimplyLaced_E6⟩,
            ⟨e.trans eE6.symm⟩⟩
        · have eE7 := cartanEIsoStar hn6.1
            (dynkinFissionGraph .E7 TauCeti.DynkinType.isSimplyLaced_E7)
            (Equiv.refl (Fin 7)) fun a b ↦ by
              change (if a = b then 0 else (- TauCeti.DynkinType.E7.cartanMatrix a b).toNat) = _
              rw [TauCeti.DynkinType.cartanMatrix_E7]
          exact ⟨.E7, ⟨TauCeti.DynkinType.valid_E7, TauCeti.DynkinType.isSimplyLaced_E7⟩,
            ⟨e.trans eE7.symm⟩⟩
        · have eE8 := cartanEIsoStar hn6.1
            (dynkinFissionGraph .E8 TauCeti.DynkinType.isSimplyLaced_E8)
            (Equiv.refl (Fin 8)) fun a b ↦ by
              change (if a = b then 0 else (- TauCeti.DynkinType.E8.cartanMatrix a b).toNat) = _
              rw [TauCeti.DynkinType.cartanMatrix_E8]
          exact ⟨.E8, ⟨TauCeti.DynkinType.valid_E8, TauCeti.DynkinType.isSimplyLaced_E8⟩,
            ⟨e.trans eE8.symm⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨.A n, ⟨TauCeti.DynkinType.valid_A.mpr (by omega),
          TauCeti.DynkinType.isSimplyLaced_A n⟩, ⟨e.trans (dynkinAIso n).symm⟩⟩
      · exact ⟨.D n, ⟨TauCeti.DynkinType.valid_D.mpr hn4,
          TauCeti.DynkinType.isSimplyLaced_D n⟩, ⟨e.trans (dynkinDIso hn4).symm⟩⟩
    · simp only [List.mem_singleton] at hd
      subst hd
      exact ⟨.A n, ⟨TauCeti.DynkinType.valid_A.mpr (by omega),
        TauCeti.DynkinType.isSimplyLaced_A n⟩, ⟨e.trans (dynkinAIso n).symm⟩⟩

/-- **ADE Dynkin diagram count (`counting.tex:1329–1332`)**: for every $n \ge 2$, the number of
isomorphism classes of $n$-node ADE Dynkin graphs (`FissionGraph.IsADEDynkin`, grounded in
`TauCeti.DynkinType`) equals `adeDynkinCount n`. -/
theorem card_adeDynkin_fissionGraphClass {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {c : FissionGraphClass // c.numVertices = n ∧
      ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ G.IsADEDynkin} = adeDynkinCount n := by
  let L := adeStarList n
  let toClass : Fin L.length →
      {c : FissionGraphClass // c.numVertices = n ∧
        ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ G.IsADEDynkin} := fun i ↦
    ⟨FissionGraphClass.of (starSupernovaDataToFissionGraph L[i]),
      by rw [FissionGraphClass.numVertices_of]
         exact card_starSupernovaDataToFissionGraph_V hn L[i],
      starSupernovaDataToFissionGraph L[i], rfl,
      (isADEDynkin_iff_exists_adeStarList hn _
        (card_starSupernovaDataToFissionGraph_V hn L[i])).mpr
        ⟨L[i], List.getElem_mem _, ⟨FissionGraph.Iso.refl _⟩⟩⟩
  have hinj : Function.Injective toClass := fun i₁ i₂ h ↦ by
    have h1 : FissionGraphClass.of (starSupernovaDataToFissionGraph L[i₁]) =
        FissionGraphClass.of (starSupernovaDataToFissionGraph L[i₂]) := congrArg Subtype.val h
    obtain ⟨e⟩ := FissionGraphClass.of_eq_iff.mp h1
    have hd_eq : L[i₁.val]'i₁.isLt = L[i₂.val]'i₂.isLt :=
      starSupernovaDataToFissionGraph_iso_imp_eq e
    exact Fin.ext (((nodup_adeStarList n).getElem_inj_iff).mp hd_eq)
  have hsurj : Function.Surjective toClass := fun ⟨c, hcV, G, hG, hade⟩ ↦ by
    have hGV : Nat.card G.V = n := by rw [← FissionGraphClass.numVertices_of, hG]; exact hcV
    obtain ⟨d, hd, ⟨e⟩⟩ := (isADEDynkin_iff_exists_adeStarList hn G hGV).mp hade
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
    exact (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hG
  refine (Nat.card_congr (Equiv.ofBijective toClass ⟨hinj, hsurj⟩)).symm.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, length_adeStarList hn]

/-- Number of non-Dynkin simply-laced supernova graphs with $n$ nodes (`counting.tex:1341`). -/
noncomputable def nonDynkinSupernovaCount (n : ℕ) : ℕ :=
  sigma 1 n - adeDynkinCount n

/-- **Non-Dynkin supernova graph count (`counting.tex:1324–1333, 1341`)**: for every $n \ge 2$,
every $n$-node ADE Dynkin graph is a simply-laced supernova graph, and the number of isomorphism
classes of non-Dynkin simply-laced supernova graphs with $n$ nodes equals
`nonDynkinSupernovaCount n = sigma 1 n - adeDynkinCount n`. -/
theorem card_nonDynkin_supernovaClass {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
      ∃ S : FissionGraph, FissionGraphClass.of S = c ∧ IsSupernovaGraph S ∧
        ¬ S.IsADEDynkin} = nonDynkinSupernovaCount n := by
  classical
  let AllS := {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
    ∃ S : FissionGraph, FissionGraphClass.of S = c ∧ IsSupernovaGraph S}
  let DynS := {c : FissionGraphClass // c.numVertices = n ∧
    ∃ G : FissionGraph, FissionGraphClass.of G = c ∧ G.IsADEDynkin}
  let NonDynS := {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
    ∃ S : FissionGraph, FissionGraphClass.of S = c ∧ IsSupernovaGraph S ∧ ¬ S.IsADEDynkin}
  let repS : AllS → FissionGraph := fun c ↦ c.2.2.2.choose
  have hrep_of : ∀ c : AllS, FissionGraphClass.of (repS c) = c.1 :=
    fun c ↦ c.2.2.2.choose_spec.1
  let eqvS : ∀ c : AllS, Fin n ≃ (repS c).V := fun c ↦
    let _ := Fintype.ofFinite (repS c).V
    (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← FissionGraphClass.numVertices_of, hrep_of c]
      exact c.2.1)).symm
  let adjMat : AllS → (Fin n → Fin n → Bool) := fun c i j ↦
    decide ((repS c).mult (eqvS c i) (eqvS c j) = 1)
  have hAllS_fin : Finite AllS :=
    Finite.of_injective adjMat fun c₁ c₂ hmat ↦ by
      apply Subtype.ext
      rw [← hrep_of c₁, ← hrep_of c₂, FissionGraphClass.of_eq_iff]
      refine ⟨{ equiv := (eqvS c₁).symm.trans (eqvS c₂), mult_comm := fun u v ↦ ?_ }⟩
      have hm₁ : (repS c₁).maxMult = 1 := by
        rw [← FissionGraphClass.maxMult_of, hrep_of c₁]; exact c₁.2.2.1
      have hm₂ : (repS c₂).maxMult = 1 := by
        rw [← FissionGraphClass.maxMult_of, hrep_of c₂]; exact c₂.2.2.1
      have hb := congrFun (congrFun hmat ((eqvS c₁).symm u)) ((eqvS c₁).symm v)
      dsimp only [adjMat] at hb
      have hle₁ := (repS c₁).mult_le_maxMult u v
      have hle₂ := (repS c₂).mult_le_maxMult (eqvS c₂ ((eqvS c₁).symm u))
        (eqvS c₂ ((eqvS c₁).symm v))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hb
      simp only [decide_eq_decide] at hb
      change (repS c₂).mult (eqvS c₂ ((eqvS c₁).symm u)) (eqvS c₂ ((eqvS c₁).symm v)) =
        (repS c₁).mult u v
      omega
  let hDyn_to_All : DynS → AllS := fun s ↦ by
    refine ⟨s.1, s.2.1, ?_, ?_⟩
    · obtain ⟨G, hG, hade⟩ := s.2.2
      have hGV : Nat.card G.V = n := by rw [← FissionGraphClass.numVertices_of, hG]; exact s.2.1
      obtain ⟨d, _, ⟨e⟩⟩ := (isADEDynkin_iff_exists_adeStarList hn G hGV).mp hade
      rw [← hG, FissionGraphClass.maxMult_of, e.maxMult_eq,
        maxMult_starSupernovaDataToFissionGraph hn d]
    · obtain ⟨G, hG, hade⟩ := s.2.2
      have hGV : Nat.card G.V = n := by rw [← FissionGraphClass.numVertices_of, hG]; exact s.2.1
      obtain ⟨d, _, ⟨e⟩⟩ := (isADEDynkin_iff_exists_adeStarList hn G hGV).mp hade
      exact ⟨starSupernovaDataToFissionGraph d,
        (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hG,
        isSupernovaGraph_starSupernovaDataToFissionGraph hn d⟩
  have : Finite DynS :=
    Finite.of_injective hDyn_to_All fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  have : Finite NonDynS :=
    Finite.of_injective
      (fun s : NonDynS ↦
        (⟨s.1, s.2.1, s.2.2.1, let ⟨S, hS, hs, _⟩ := s.2.2.2; ⟨S, hS, hs⟩⟩ : AllS))
      fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  have hsplit : Nat.card DynS + Nat.card NonDynS = Nat.card AllS := by
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun x ↦ match x with
          | Sum.inl s => hDyn_to_All s
          | Sum.inr s => ⟨s.1, s.2.1, s.2.2.1, let ⟨S, hS, hs, _⟩ := s.2.2.2; ⟨S, hS, hs⟩⟩
        invFun := fun c ↦
          if h : ∃ G : FissionGraph, FissionGraphClass.of G = c.1 ∧ G.IsADEDynkin then
            Sum.inl ⟨c.1, c.2.1, h⟩
          else
            Sum.inr ⟨c.1, c.2.1, c.2.2.1, by
              obtain ⟨S, hS, hsup⟩ := c.2.2.2
              exact ⟨S, hS, hsup, fun hade ↦ h ⟨S, hS, hade⟩⟩⟩
        left_inv := fun x ↦ by
          rcases x with s | s
          · dsimp only [hDyn_to_All]
            simp only [s.2.2, ↓reduceDIte]
            rfl
          · dsimp only
            have hnot : ¬ ∃ G : FissionGraph, FissionGraphClass.of G = s.1 ∧ G.IsADEDynkin := by
              rintro ⟨G, hG, hade⟩
              obtain ⟨S, hS, _, hnot_ade⟩ := s.2.2.2
              obtain ⟨e⟩ := FissionGraphClass.of_eq_iff.mp (hS.trans hG.symm)
              exact hnot_ade ((isADEDynkin_iff_of_iso e).mpr hade)
            simp only [hnot, ↓reduceDIte]
            rfl
        right_inv := fun c ↦ by
          dsimp only [hDyn_to_All]
          split_ifs <;> rfl }
  have hDyn : Nat.card DynS = adeDynkinCount n := card_adeDynkin_fissionGraphClass hn
  have hAll : Nat.card AllS = sigma 1 n := rfl
  rw [hDyn, hAll] at hsplit
  change Nat.card NonDynS = sigma 1 n - adeDynkinCount n
  omega

/-- **Table 4 (`counting.tex:1338–1356`)**: counts of star-shaped ($N_2(n)$), non-star
($\sigma(1, n) - N_2(n)$), total ($\sigma(1, n)$), and non-Dynkin simply-laced supernova graphs
for $2 \le n \le 10$. -/
theorem table4_simply_laced_supernovas :
    ([2, 3, 4, 5, 6, 7, 8, 9, 10].map N2 =
      [1, 1, 2, 3, 5, 8, 12, 18, 26]) ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n ↦ sigma 1 n - N2 n) =
      [0, 1, 4, 11, 31, 70, 160, 332, 683]) ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10].map (sigma 1) =
      [1, 2, 6, 14, 36, 78, 172, 350, 709]) ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10].map nonDynkinSupernovaCount =
      [0, 1, 4, 12, 33, 75, 169, 348, 707]) := by
  have hN2_eval : ∀ n : ℕ, 2 ≤ n → N2 n = PhiTable 2 (n - 1) - (n - 1) / 2 := by
    intro n hn
    rw [lemma9_N2_star_shaped_count hn, ← Phi_two_eq_partition (by omega), Phi_eq_PhiTable]
  have hsig_eval : ∀ n : ℕ, 2 ≤ n →
      sigma 1 n = phiTable 3 n + 1 -
        ∑ i ∈ Finset.range (n - 2 + 1), if i = 0 then 1 else PhiTable 2 i := by
    intro n hn
    rw [corollary10_sigma_one_eq hn, psi_eq_phi_succ (by omega : 1 ≤ 2) n,
      phi_eq_phiTable 3 n, theta_eq_sum_PhiTable (n - 2)]
  simp only [List.map_cons, List.map_nil, nonDynkinSupernovaCount,
    hN2_eval 2 (by omega), hN2_eval 3 (by omega), hN2_eval 4 (by omega), hN2_eval 5 (by omega),
    hN2_eval 6 (by omega), hN2_eval 7 (by omega), hN2_eval 8 (by omega), hN2_eval 9 (by omega),
    hN2_eval 10 (by omega),
    hsig_eval 2 (by omega), hsig_eval 3 (by omega), hsig_eval 4 (by omega), hsig_eval 5 (by omega),
    hsig_eval 6 (by omega), hsig_eval 7 (by omega), hsig_eval 8 (by omega), hsig_eval 9 (by omega),
    hsig_eval 10 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **Figure 10 / `counting.tex:1362–1372`**: there are $1 + 4 + 12 = 17$ non-Dynkin simple
supernova graphs with $3, 4$, or $5$ nodes. -/
theorem nonDynkinSupernova_three_to_five_sum :
    nonDynkinSupernovaCount 3 = 1 ∧
    nonDynkinSupernovaCount 4 = 4 ∧
    nonDynkinSupernovaCount 5 = 12 ∧
    nonDynkinSupernovaCount 3 + nonDynkinSupernovaCount 4 + nonDynkinSupernovaCount 5 = 17 := by
  have h := table4_simply_laced_supernovas.2.2.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  rcases h with ⟨_, h3, h4, h5, _⟩
  exact ⟨h3, h4, h5, by omega⟩

end Papers.arxiv_2410_23358
