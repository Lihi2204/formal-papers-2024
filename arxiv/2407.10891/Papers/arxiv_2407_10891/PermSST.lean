module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10891.AllOrdersPerm
public import Papers.arxiv_2407_10891.PreludeSST

/-!
# The All-Orders Semi-Simplicial Type `Perm X μ` and Sections of `Perm X μ → coSk X`

Formalizes the Part II Finale characterization of Kolomatskaia, *You Wouldn't Permutahedron*
(`arXiv:2407.10891`, line 766):

* `PermSimplex X μ n`: an `n`-simplex of the permutahedral semi-simplicial type `Perm X μ`,
  carrying its `(n + 1)`-tuple of vertices `verts : Fin (n + 1) → X` and compatible continuous
  cube fillers on every nonempty subset `B ⊆ Fin (n + 1)`.
* `PermSimplex.face` and `PermSimplex.face_comp_eq`: strict semi-simplicial face maps
  `∂_k ∘ ∂_l = ∂_{l-1} ∘ ∂_k` (`k < l`).
* `PermSimplex.proj` and `PermSimplex.proj_face`: canonical projection `Perm X μ → coSk X`
  commuting strictly with all face maps.
* `PermSSTSection X μ` and `infinitelyCoherentCommEquivSection`: equivalence between
  `InfinitelyCoherentComm X μ` and semi-simplicial sections of `Perm X μ → coSk X`, inhabited by
  both `commPermSSTSection` and `leftProjPermSSTSection`.

All theorems are proved under standard Lean axioms.

## Main declarations

* `PermSimplex`, `PermSimplex.ext`, `PermSimplex.face`, `PermSimplex.face_comp_eq`,
  `PermSimplex.proj`, `PermSimplex.proj_face`.
* `PermSSTSection`, `InfinitelyCoherentComm.toSection`,
  `PermSSTSection.toInfinitelyCoherentComm`, `infinitelyCoherentCommEquivSection`.
* `commPermSSTSection`, `leftProjPermSSTSection`: concrete commutative and non-commutative
  sections of `Perm X μ → coSk X`.

## Source correspondence

* Part II Finale (`main.tex`, line 766): `PermSimplex`, `PermSSTSection`,
  `infinitelyCoherentCommEquivSection`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

universe u

public noncomputable section

open scoped Topology
open PermFacet

private theorem orderIsoOfFin_cast_k {α : Type*} [LinearOrder α] (B : Finset α)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : B.card = k₁) (h₂ : B.card = k₂) (m : Fin k₁) :
    (B.orderIsoOfFin h₁ m).1 = (B.orderIsoOfFin h₂ (Fin.cast hk m)).1 := by
  subst hk; rfl

/-- Reindex a `MooreCube m` along an equality `h : m = n`. -/
def castCube {m n : ℕ} (h : m = n) (p : MooreCube m) : MooreCube n :=
  fun j ↦ p (Fin.cast h.symm j)

/-- `castCube h : MooreCube m → MooreCube n` is continuous. -/
theorem continuous_castCube {m n : ℕ} (h : m = n) :
    Continuous (castCube h) :=
  continuous_pi fun j ↦ continuous_apply (Fin.cast h.symm j)

/-- Real coordinate of `castCube h p` at index `j`. -/
@[simp] theorem castCube_apply_coe {m n : ℕ} (h : m = n) (p : MooreCube m) (j : Fin n) :
    (castCube h p j : ℝ) = (p (Fin.cast h.symm j) : ℝ) := by rfl

private theorem getElem_map_attach_sst {α β : Type*} (L : List α)
    (f : {x // x ∈ L} → β) (i : ℕ) (hi : i < (L.attach.map f).length) :
    (L.attach.map f)[i]'hi =
      f ⟨L[i]'(by simpa using hi), List.getElem_mem (by simpa using hi)⟩ := by
  rw [List.getElem_map, List.getElem_attach]

/-- An `n`-simplex of the all-orders permutahedral semi-simplicial type `Perm X μ`:
an `(n + 1)`-tuple of vertices `verts : Fin (n + 1) → X` together with a compatible system of
continuous cube fillers on every nonempty subset `B ⊆ Fin (n + 1)` satisfying all permutahedral
facet-product equations. -/
structure PermSimplex (X : Type u) [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (n : ℕ) where
  /-- The `n + 1` letters indexing the `n`-simplex (`coSk X` projection). -/
  verts : Fin (n + 1) → X
  /-- Continuous permutahedron cube filler for every nonempty subset `B` of the `n + 1` letters. -/
  cell : ∀ (B : Finset (Fin (n + 1))), B.Nonempty → C(MooreCube (B.card - 1), X)
  /-- Normalization on singleton subsets `{i}`: constant value `verts i`. -/
  singleton_eq : ∀ (i : Fin (n + 1)) (p : MooreCube (({i} : Finset (Fin (n + 1))).card - 1)),
    cell {i} (Finset.singleton_nonempty i) p = verts i
  /-- Facet-product coherence on every nonempty subset `B` and every facet `F` of `B`. -/
  facet_compat : ∀ (B : Finset (Fin (n + 1))) (hB : B.Nonempty)
    (F : PermFacet (B.card - 1)) (p : MooreCube (B.card - 1)) (hp : p ∈ F.closedRegion),
    cell B hB p =
      mulList μ
        (F.1.attach.map fun ⟨C, hC⟩ ↦
          let eB := B.orderIsoOfFin (by have := hB.card_pos; omega)
          let D : Finset (Fin (n + 1)) :=
            C.map ⟨fun m ↦ (eB m).1, fun a b h ↦ eB.injective (Subtype.ext h)⟩
          have hD : D.Nonempty := (F.nonempty_of_mem hC).map
          have hcard : C.card - 1 = D.card - 1 := by simp [D]
          cell D hD (castCube hcard (F.blockLocalPoint hC p hp)))
        (facet_attach_map_ne_nil F _)

namespace PermSimplex

variable {X : Type u} [TopologicalSpace X] {μ : X → X → X} [IsStrictlyAssociativeMul X μ]

private theorem orderIsoOfFin_succAbove_eq {n : ℕ} (k : Fin (n + 2))
    {B : Finset (Fin (n + 1))} (hB : B.Nonempty) :
    let B' : Finset (Fin (n + 2)) := B.map ⟨k.succAbove, k.succAbove_right_injective⟩
    ∀ m : Fin ((B.card - 1) + 1),
      k.succAbove (B.orderIsoOfFin (k := (B.card - 1) + 1)
          (by have := hB.card_pos; omega) m).1 =
        (B'.orderIsoOfFin (k := (B'.card - 1) + 1)
          (by rw [Finset.card_map]; have := hB.card_pos; omega)
          (Fin.cast (m := (B'.card - 1) + 1) (by rw [Finset.card_map]) m)).1 := by
  intro B'
  have hB'card : B'.card = B.card := Finset.card_map _
  set e1 := B.orderIsoOfFin (k := (B.card - 1) + 1) (by have := hB.card_pos; omega)
  set e2 := B'.orderIsoOfFin (k := (B'.card - 1) + 1)
    (by rw [hB'card]; have := hB.card_pos; omega)
  let f : Fin ((B.card - 1) + 1) → B' := fun m ↦
    ⟨k.succAbove (e1 m).1, Finset.mem_map.2 ⟨(e1 m).1, (e1 m).2, rfl⟩⟩
  have hstrict : StrictMono f := fun a b h ↦ Fin.strictMono_succAbove k (e1.strictMono h)
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_map.1 hx with ⟨y, hy, rfl⟩
    exact ⟨e1.symm ⟨y, hy⟩, Subtype.ext (by simp [f])⟩
  let iso : Fin ((B.card - 1) + 1) ≃o B' := hstrict.orderIsoOfSurjective f hsurj
  intro m
  have huniq : iso.trans e2.symm = Fin.castOrderIso (by rw [hB'card]) := Subsingleton.elim _ _
  have := congrArg (fun g : Fin ((B.card - 1) + 1) ≃o Fin ((B'.card - 1) + 1) ↦ (e2 (g m)).1) huniq
  simpa [iso, f, OrderIso.trans_apply] using this

/-- Canonical `k`-th face map `∂_k : PermSimplex X μ (n + 1) → PermSimplex X μ n` deleting vertex
`k : Fin (n + 2)` via `k.succAbove`. -/
def face {n : ℕ} (k : Fin (n + 2)) (σ : PermSimplex X μ (n + 1)) : PermSimplex X μ n where
  verts i := σ.verts (k.succAbove i)
  cell B hB :=
    let B' : Finset (Fin (n + 2)) := B.map ⟨k.succAbove, k.succAbove_right_injective⟩
    have hB' : B'.Nonempty := hB.map
    have hcard : B.card - 1 = B'.card - 1 := by simp [B']
    ⟨fun p ↦ σ.cell B' hB' (castCube hcard p),
      (σ.cell B' hB').continuous.comp (continuous_castCube hcard)⟩
  singleton_eq i p := by
    change σ.cell (({i} : Finset (Fin (n + 1))).map
      ⟨k.succAbove, k.succAbove_right_injective⟩) _ _ = σ.verts (k.succAbove i)
    have hsing : ({i} : Finset (Fin (n + 1))).map ⟨k.succAbove, k.succAbove_right_injective⟩ =
        {k.succAbove i} := by simp
    have hce : ∀ (D₁ D₂ : Finset (Fin (n + 2))) (hD : D₁ = D₂)
        (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty)
        (q₁ : MooreCube (D₁.card - 1)) (q₂ : MooreCube (D₂.card - 1)),
        (∀ j : Fin (D₁.card - 1), (q₁ j : ℝ) = (q₂ (Fin.cast (by rw [hD]) j) : ℝ)) →
        σ.cell D₁ h₁ q₁ = σ.cell D₂ h₂ q₂ := by
      intro D₁ D₂ hD h₁ h₂ q₁ q₂ hq; subst hD; congr 1; ext j; exact hq j
    exact (hce _ _ hsing _ (Finset.singleton_nonempty (k.succAbove i)) _
      (fun j ↦ Fin.elim0 (Fin.cast (by simp) j))
      (fun j ↦ (Fin.elim0 (Fin.cast (by simp) j)))).trans (σ.singleton_eq (k.succAbove i) _)
  facet_compat B hB F p hp := by
    set B' : Finset (Fin (n + 2)) := B.map ⟨k.succAbove, k.succAbove_right_injective⟩
    have hB' : B'.Nonempty := hB.map
    have hcardB : B'.card - 1 = B.card - 1 := by simp [B']
    have heB := orderIsoOfFin_succAbove_eq k hB
    change σ.cell B' hB' (castCube hcardB.symm p) = _
    have hstep : ∀ (d : ℕ) (hd : B'.card - 1 = d) (G : PermFacet d) (q : MooreCube d)
        (hq : q ∈ G.closedRegion) (hBd : B.card - 1 = d),
        σ.cell B' hB' (castCube hd.symm q) =
          mulList μ
            (G.1.attach.map fun ⟨C, hC⟩ ↦
              let eB := B.orderIsoOfFin (k := d + 1) (by have := hB.card_pos; omega)
              let D : Finset (Fin (n + 1)) :=
                C.map ⟨fun m ↦ (eB m).1, fun a b h ↦ eB.injective (Subtype.ext h)⟩
              let D' : Finset (Fin (n + 2)) := D.map ⟨k.succAbove, k.succAbove_right_injective⟩
              have hD' : D'.Nonempty := ((G.nonempty_of_mem hC).map).map
              have hcardD : C.card - 1 = D'.card - 1 := by simp [D', D]
              σ.cell D' hD' (castCube hcardD (G.blockLocalPoint hC q hq)))
            (facet_attach_map_ne_nil G _) := by
      intro d hd G q hq hBd
      subst hd
      have hcompat := σ.facet_compat B' hB' G (castCube rfl q) hq
      refine hcompat.trans ?_
      refine mulList_congr μ ?_ _
      refine List.ext_getElem (by simp only [List.length_map, List.length_attach])
        fun i hi₁ hi₂ ↦ ?_
      rw [getElem_map_attach_sst, getElem_map_attach_sst]
      dsimp only
      have hiG : i < G.1.length := by simpa only [List.length_map, List.length_attach] using hi₁
      set C := G.1[i]'hiG
      have hheB : ∀ m : Fin ((B'.card - 1) + 1),
          k.succAbove (B.orderIsoOfFin (k := (B'.card - 1) + 1)
              (by have := hB.card_pos; omega) m).1 =
            (B'.orderIsoOfFin (k := (B'.card - 1) + 1)
              (by have := hB'.card_pos; omega) m).1 := by
        intro m
        have h1 := heB (Fin.cast (by omega) m)
        have hcast1 : Fin.cast (m := (B'.card - 1) + 1) (by rw [Finset.card_map])
            (Fin.cast (by omega) m) = m := Fin.ext rfl
        have hcast2 := orderIsoOfFin_cast_k B (by omega : (B'.card - 1) + 1 = (B.card - 1) + 1)
          (by have := hB.card_pos; omega) (by have := hB.card_pos; omega) m
        rw [hcast1] at h1
        exact (congrArg k.succAbove hcast2).trans h1
      have hD_eq :
          C.map ⟨fun m ↦ (B'.orderIsoOfFin (k := (B'.card - 1) + 1)
              (by have := hB'.card_pos; omega) m).1,
              fun a b h ↦ (B'.orderIsoOfFin _).injective (Subtype.ext h)⟩ =
          (C.map ⟨fun m ↦ (B.orderIsoOfFin (k := (B'.card - 1) + 1)
              (by have := hB.card_pos; omega) m).1,
              fun a b h ↦ (B.orderIsoOfFin _).injective (Subtype.ext h)⟩).map
            ⟨k.succAbove, k.succAbove_right_injective⟩ := by
        ext x
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨m, hm, rfl⟩
          exact ⟨(B.orderIsoOfFin (k := (B'.card - 1) + 1)
            (by have := hB.card_pos; omega) m).1, ⟨m, hm, rfl⟩, hheB m⟩
        · rintro ⟨y, ⟨m, hm, rfl⟩, rfl⟩
          exact ⟨m, hm, (hheB m).symm⟩
      have hce : ∀ (D₁ D₂ : Finset (Fin (n + 2))) (hD : D₁ = D₂)
          (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty)
          (q₁ : MooreCube (D₁.card - 1)) (q₂ : MooreCube (D₂.card - 1)),
          (∀ j : Fin (D₁.card - 1), (q₁ j : ℝ) = (q₂ (Fin.cast (by rw [hD]) j) : ℝ)) →
          σ.cell D₁ h₁ q₁ = σ.cell D₂ h₂ q₂ := by
        intro D₁ D₂ hD h₁ h₂ q₁ q₂ hq'; subst hD; congr 1; ext j; exact hq' j
      exact hce _ _ hD_eq _ _ _ _ fun j ↦ by rw [castCube_apply_coe, castCube_apply_coe]; rfl
    refine (hstep (B.card - 1) hcardB F p hp rfl).trans ?_
    refine mulList_congr μ ?_ _
    refine List.ext_getElem (by simp only [List.length_map, List.length_attach]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_map_attach_sst, getElem_map_attach_sst]
    dsimp only [ContinuousMap.coe_mk]
    refine congrArg _ (funext fun j ↦ MooreInterval.ext ?_)
    rw [castCube_apply_coe, castCube_apply_coe, castCube_apply_coe]
    congr 2

/-- Extensionality for `PermSimplex`: two simplices with equal vertices and equal cell maps on all
nonempty subsets are equal. -/
@[ext] theorem ext {n : ℕ} {σ₁ σ₂ : PermSimplex X μ n}
    (hv : σ₁.verts = σ₂.verts)
    (hc : ∀ (B : Finset (Fin (n + 1))) (hB : B.Nonempty) (p : MooreCube (B.card - 1)),
      σ₁.cell B hB p = σ₂.cell B hB p) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; simp only [mk.injEq]
  refine ⟨hv, funext fun B ↦ funext fun hB ↦ ?_⟩
  ext p; exact hc B hB p

/-- Strict semi-simplicial face identity `∂_k ∘ ∂_l = ∂_{l-1} ∘ ∂_k` (`k < l`) on `PermSimplex`. -/
theorem face_comp_eq {n k l : ℕ} (hkl : k < l) (hl : l < n + 3) (σ : PermSimplex X μ (n + 2)) :
    (σ.face ⟨l, hl⟩).face ⟨k, by omega⟩ =
      (σ.face ⟨k, by omega⟩).face ⟨l - 1, by omega⟩ := by
  have hsa : ∀ i : Fin (n + 1),
      (⟨l, hl⟩ : Fin (n + 3)).succAbove ((⟨k, by omega⟩ : Fin (n + 2)).succAbove i) =
        (⟨k, by omega⟩ : Fin (n + 3)).succAbove
          ((⟨l - 1, by omega⟩ : Fin (n + 2)).succAbove i) := by
    intro i
    have h1 := congrArg (fun f : C(coskeletalSpace (Fin (n + 3)) (n + 2),
        coskeletalSpace (Fin (n + 3)) n) ↦ f id i)
      (coskeletalFace_comp_eq (Fin (n + 3)) n k l hkl hl)
    simpa [coskeletalFace_apply] using h1
  apply PermSimplex.ext
  · funext i; exact congrArg σ.verts (hsa i)
  · intro B hB p
    change σ.cell ((B.map _).map _) _ _ = σ.cell ((B.map _).map _) _ _
    have hB_eq : (B.map ⟨(⟨k, by omega⟩ : Fin (n + 2)).succAbove,
          Fin.succAbove_right_injective⟩).map
          ⟨(⟨l, hl⟩ : Fin (n + 3)).succAbove, Fin.succAbove_right_injective⟩ =
        (B.map ⟨(⟨l - 1, by omega⟩ : Fin (n + 2)).succAbove,
          Fin.succAbove_right_injective⟩).map
          ⟨(⟨k, by omega⟩ : Fin (n + 3)).succAbove, Fin.succAbove_right_injective⟩ := by
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, (hsa y).symm⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, hsa y⟩
    have hce : ∀ (D₁ D₂ : Finset (Fin (n + 3))) (hD : D₁ = D₂)
        (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty)
        (q₁ : MooreCube (D₁.card - 1)) (q₂ : MooreCube (D₂.card - 1)),
        (∀ j : Fin (D₁.card - 1), (q₁ j : ℝ) = (q₂ (Fin.cast (by rw [hD]) j) : ℝ)) →
        σ.cell D₁ h₁ q₁ = σ.cell D₂ h₂ q₂ := by
      intro D₁ D₂ hD h₁ h₂ q₁ q₂ hq; subst hD; congr 1; ext j; exact hq j
    exact hce _ _ hB_eq _ _ _ _ fun j ↦ by simp [castCube_apply_coe]

/-- Canonical projection `Perm X μ → coSk X` forgetting the permutahedral cube fillers and
retaining only the `(n + 1)`-tuple of vertices. -/
def proj {n : ℕ} (σ : PermSimplex X μ n) : coskeletalSpace X n := σ.verts

/-- The projection `Perm X μ → coSk X` commutes strictly with every face map `∂_k`. -/
@[simp] theorem proj_face {n : ℕ} (k : Fin (n + 2)) (σ : PermSimplex X μ (n + 1)) :
    (σ.face k).proj = coskeletalFace X n k σ.proj := by
  funext i; simp [face, proj, coskeletalFace_apply]

end PermSimplex

/-- A **section of the projection `Perm X μ → coSk X`** (`main.tex`, Part II Finale line 766):
a functorial assignment of an `n`-simplex `PermSimplex X μ n` to every `(n + 1)`-tuple of letters
`v : Fin (n + 1) → X` commuting strictly with all semi-simplicial face maps and projecting back to
`v`. -/
structure PermSSTSection (X : Type u) [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] where
  /-- Assigned `n`-simplex in `Perm X μ` for each `(n + 1)`-tuple of letters `v`. -/
  toSimplex : ∀ n : ℕ, coskeletalSpace X n → PermSimplex X μ n
  /-- Section condition: projecting back to `coSk X` recovers `v`. -/
  proj_toSimplex : ∀ (n : ℕ) (v : coskeletalSpace X n), (toSimplex n v).proj = v
  /-- Semi-simplicial functoriality: commuting with every face map `∂_k`. -/
  face_toSimplex : ∀ (n : ℕ) (k : Fin (n + 2)) (v : coskeletalSpace X (n + 1)),
    (toSimplex (n + 1) v).face k = toSimplex n (coskeletalFace X n k v)

private theorem orderIsoOfFin_univ_apply {n : ℕ}
    (hcard : (Finset.univ : Finset (Fin (n + 1))).card =
      ((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)
    (m : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)) :
    ((Finset.univ : Finset (Fin (n + 1))).orderIsoOfFin hcard m).1 =
      Fin.cast (by simp) m := by
  let g : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1) →
      (Finset.univ : Finset (Fin (n + 1))) := fun r ↦ ⟨Fin.cast (by simp) r, Finset.mem_univ _⟩
  have hstrict : StrictMono g := fun _ _ h ↦ h
  have hsurj : Function.Surjective g := fun ⟨x, _⟩ ↦
    ⟨Fin.cast (by simp) x, Subtype.ext (Fin.ext rfl)⟩
  let iso : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1) ≃o
      (Finset.univ : Finset (Fin (n + 1))) := hstrict.orderIsoOfSurjective g hsurj
  have huniq : ((Finset.univ : Finset (Fin (n + 1))).orderIsoOfFin hcard).trans iso.symm =
      OrderIso.refl _ := Subsingleton.elim _ _
  have h1 := congrArg (fun f ↦ (iso (f m)).1) huniq
  rw [OrderIso.trans_apply, OrderIso.apply_symm_apply, OrderIso.refl_apply] at h1
  exact h1

private theorem permSSTSection_cell_eq_top {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    [IsStrictlyAssociativeMul X μ] (S : PermSSTSection X μ) :
    ∀ {m : ℕ} (w : coskeletalSpace X m) (B : Finset (Fin (m + 1))) (hB : B.Nonempty)
      (q : MooreCube (B.card - 1)),
      (S.toSimplex m w).cell B hB q =
        (S.toSimplex (B.card - 1) (restrictTuple w hB)).cell Finset.univ Finset.univ_nonempty
          (castCube (by simp) q)
  | 0, w, B, hB, q => by
    have hBu : B = Finset.univ := by
      ext x; fin_cases x; rcases hB with ⟨y, hy⟩; fin_cases y; simpa using hy
    subst hBu
    have hdim0 : (Finset.univ : Finset (Fin 1)).card - 1 = 0 := by simp
    have hcast0 : ∀ (k : ℕ) (hk : k = 0) (w' : coskeletalSpace X k)
        (hw' : ∀ i : Fin (k + 1), w' i = w (Fin.cast (by omega) i))
        (q' : MooreCube ((Finset.univ : Finset (Fin (k + 1))).card - 1)),
        (S.toSimplex k w').cell Finset.univ Finset.univ_nonempty q' =
          (S.toSimplex 0 w).cell Finset.univ Finset.univ_nonempty q := by
      intro k hk w' hw' q'; subst hk
      rw [show w' = w from funext hw']; congr 1
      ext j; exact Fin.elim0 (Fin.cast (by simp) j)
    refine (hcast0 _ hdim0 _ (fun i ↦ ?_) _).symm
    rw [restrictTuple_apply]; congr 1; exact Fin.ext (by omega)
  | m + 1, w, B, hB, q => by
    by_cases hBu : B = Finset.univ
    · subst hBu
      have hdim : (Finset.univ : Finset (Fin (m + 2))).card - 1 = m + 1 := by simp
      have hcast_u : ∀ (k : ℕ) (hk : k = m + 1) (w' : coskeletalSpace X k)
          (hw' : ∀ i : Fin (k + 1), w' i = w (Fin.cast (by omega) i))
          (q' : MooreCube ((Finset.univ : Finset (Fin (k + 1))).card - 1)),
          (∀ j : Fin ((Finset.univ : Finset (Fin (k + 1))).card - 1),
            (q' j : ℝ) = (q (Fin.cast (by simp [hk]) j) : ℝ)) →
          (S.toSimplex k w').cell Finset.univ Finset.univ_nonempty q' =
            (S.toSimplex (m + 1) w).cell Finset.univ Finset.univ_nonempty q := by
        intro k hk w' hw' q' hq'; subst hk
        rw [show w' = w from funext hw']; congr 1; ext j; exact hq' j
      symm
      refine hcast_u _ hdim _ (fun i ↦ ?_) _ (fun j ↦ by rw [castCube_apply_coe])
      rw [restrictTuple_apply, orderIsoOfFin_univ_apply]
    · have hex : ∃ k : Fin (m + 2), k ∉ B := by
        by_contra hall; push Not at hall
        exact hBu (Finset.eq_univ_iff_forall.2 hall)
      rcases hex with ⟨k, hk⟩
      set B₀ : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ k.succAbove i ∈ B
      have hB_map : B₀.map ⟨k.succAbove, k.succAbove_right_injective⟩ = B := by
        ext x
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, B₀, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ hi, fun hx ↦ by
          rcases Fin.exists_succAbove_eq (show x ≠ k from fun h ↦ hk (h ▸ hx)) with ⟨i, rfl⟩
          exact ⟨i, hx, rfl⟩⟩
      have hB₀ : B₀.Nonempty := by
        rcases hB with ⟨x, hx⟩
        rcases Fin.exists_succAbove_eq (show x ≠ k from fun h ↦ hk (h ▸ hx)) with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
      have hcard0 : B₀.card = B.card := by rw [← hB_map, Finset.card_map]
      have hface := congrArg (fun τ : PermSimplex X μ m ↦
        τ.cell B₀ hB₀ (castCube (by omega : B.card - 1 = B₀.card - 1) q)) (S.face_toSimplex m k w)
      dsimp only [PermSimplex.face, ContinuousMap.coe_mk] at hface
      have hcell_B : (S.toSimplex (m + 1) w).cell B hB q =
          (S.toSimplex (m + 1) w).cell (B₀.map ⟨k.succAbove, k.succAbove_right_injective⟩)
            hB₀.map (castCube (by simp : B₀.card - 1 =
              (B₀.map ⟨k.succAbove, k.succAbove_right_injective⟩).card - 1)
              (castCube (by omega : B.card - 1 = B₀.card - 1) q)) := by
        have hce : ∀ (D₁ D₂ : Finset (Fin (m + 2))) (hD : D₁ = D₂)
            (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty)
            (q₁ : MooreCube (D₁.card - 1)) (q₂ : MooreCube (D₂.card - 1)),
            (∀ j : Fin (D₁.card - 1), (q₁ j : ℝ) = (q₂ (Fin.cast (by rw [hD]) j) : ℝ)) →
            (S.toSimplex (m + 1) w).cell D₁ h₁ q₁ =
              (S.toSimplex (m + 1) w).cell D₂ h₂ q₂ := by
          intro D₁ D₂ hD h₁ h₂ q₁ q₂ hq'; subst hD; congr 1; ext j; exact hq' j
        exact hce _ _ hB_map.symm _ _ _ _ fun j ↦ by
          rw [castCube_apply_coe, castCube_apply_coe]; rfl
      rw [hcell_B, hface, permSSTSection_cell_eq_top S (coskeletalFace X m k w) B₀ hB₀ _]
      have heB := PermSimplex.orderIsoOfFin_succAbove_eq k hB₀
      have hcast_top : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
          (w₁ : coskeletalSpace X k₁) (w₂ : coskeletalSpace X k₂)
          (q₁ : MooreCube ((Finset.univ : Finset (Fin (k₁ + 1))).card - 1))
          (q₂ : MooreCube ((Finset.univ : Finset (Fin (k₂ + 1))).card - 1)),
          (∀ r : Fin (k₁ + 1), w₁ r = w₂ (Fin.cast (by omega) r)) →
          (∀ j : Fin ((Finset.univ : Finset (Fin (k₁ + 1))).card - 1),
            (q₁ j : ℝ) = (q₂ (Fin.cast (by simp [hk]) j) : ℝ)) →
          (S.toSimplex k₁ w₁).cell Finset.univ Finset.univ_nonempty q₁ =
            (S.toSimplex k₂ w₂).cell Finset.univ Finset.univ_nonempty q₂ := by
        intro k₁ k₂ hk w₁ w₂ q₁ q₂ hw hq'; subst hk
        rw [show w₁ = w₂ from funext hw]; congr 1; ext j; exact hq' j
      refine hcast_top _ _ (by omega) _ _ _ _ (fun r ↦ ?_)
        (fun j ↦ by rw [castCube_apply_coe, castCube_apply_coe, castCube_apply_coe]; rfl)
      simp only [restrictTuple_apply, coskeletalFace_apply]
      have h1 := heB r
      have hcongr : ∀ (D₁ D₂ : Finset (Fin (m + 2))) (hD : D₁ = D₂)
          (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty) (idx : Fin ((D₁.card - 1) + 1)),
          (D₁.orderIsoOfFin (k := (D₁.card - 1) + 1) (by have := h₁.card_pos; omega) idx).1 =
            (D₂.orderIsoOfFin (k := (D₂.card - 1) + 1) (by have := h₂.card_pos; omega)
              (Fin.cast (by rw [hD]) idx)).1 := by
        intro D₁ D₂ hD _ _ _; subst hD; rfl
      have h2 := hcongr _ B hB_map hB₀.map hB (Fin.cast (by rw [Finset.card_map]) r)
      exact congrArg w (h1.trans (h2.trans
        (congrArg (fun idx ↦ (B.orderIsoOfFin (k := (B.card - 1) + 1)
          (by have := hB.card_pos; omega) idx).1) (Fin.ext rfl))))

/-- Build a section of `Perm X μ → coSk X` from an `InfinitelyCoherentComm X μ`. -/
def InfinitelyCoherentComm.toSection {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    [IsStrictlyAssociativeMul X μ] (H : InfinitelyCoherentComm X μ) :
    PermSSTSection X μ where
  toSimplex n v :=
    { verts := v
      cell := fun B hB ↦ H.simplex (B.card - 1) (restrictTuple v hB)
      singleton_eq := fun i p ↦ by
        have hzero : ∀ (k : ℕ) (hk : k = 0) (w : Fin (k + 1) → X) (q : MooreCube k),
            H.simplex k w q = w ⟨0, by omega⟩ := by
          intro k hk w q; subst hk; exact H.zero_eq w q
        rw [hzero _ (by simp) _ p, restrictTuple_apply]
        have hmem := (({i} : Finset (Fin (n + 1))).orderIsoOfFin
          (k := ({i} : Finset (Fin (n + 1))).card - 1 + 1) (by simp) ⟨0, by simp⟩).2
        rw [Finset.mem_singleton.1 hmem]
      facet_compat := fun B hB F p hp ↦ by
        rw [H.facet_eq F (restrictTuple v hB) p hp, facetEval_def]
        refine mulList_congr μ ?_ _
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        rw [getElem_map_attach_sst, getElem_map_attach_sst]
        set C := F.1[i]'(by simpa using hi₁)
        have hC : C ∈ F.1 := List.getElem_mem _
        set eB := B.orderIsoOfFin (k := (B.card - 1) + 1) (by have := hB.card_pos; omega)
        set D : Finset (Fin (n + 1)) :=
          C.map ⟨fun m ↦ (eB m).1, fun a b h ↦ eB.injective (Subtype.ext h)⟩
        have hcard : C.card - 1 = D.card - 1 := by simp [D]
        have hcast_eq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
            (w₁ : Fin (k₁ + 1) → X) (w₂ : Fin (k₂ + 1) → X)
            (q₁ : MooreCube k₁) (q₂ : MooreCube k₂),
            (∀ m : Fin (k₁ + 1), w₁ m = w₂ (Fin.cast (by omega) m)) →
            (∀ j : Fin k₁, (q₁ j : ℝ) = (q₂ (Fin.cast hk j) : ℝ)) →
            H.simplex k₁ w₁ q₁ = H.simplex k₂ w₂ q₂ := by
          intro k₁ k₂ hk w₁ w₂ q₁ q₂ hw hq'; subst hk
          rw [show w₁ = w₂ from funext hw,
            show q₁ = q₂ from funext fun j ↦ MooreInterval.ext (hq' j)]
        refine hcast_eq _ _ hcard _ _ _ _ (fun m ↦ ?_)
          (fun j ↦ by rw [castCube_apply_coe]; rfl)
        simp only [restrictTuple_apply]
        exact congrArg v (orderIsoOfFin_comp_map_block hB (F.nonempty_of_mem hC) m) }
  proj_toSimplex _ _ := rfl
  face_toSimplex n k v := by
    apply PermSimplex.ext
    · funext i; simp [PermSimplex.face, coskeletalFace_apply]
    · intro B hB p
      dsimp only [PermSimplex.face, ContinuousMap.coe_mk]
      set B' : Finset (Fin (n + 2)) := B.map ⟨k.succAbove, k.succAbove_right_injective⟩
      have hcard : B'.card - 1 = B.card - 1 := by simp [B']
      have heB := PermSimplex.orderIsoOfFin_succAbove_eq k hB
      have hcast_eq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
          (w₁ : Fin (k₁ + 1) → X) (w₂ : Fin (k₂ + 1) → X)
          (q₁ : MooreCube k₁) (q₂ : MooreCube k₂),
          (∀ m : Fin (k₁ + 1), w₁ m = w₂ (Fin.cast (by omega) m)) →
          (∀ j : Fin k₁, (q₁ j : ℝ) = (q₂ (Fin.cast hk j) : ℝ)) →
          H.simplex k₁ w₁ q₁ = H.simplex k₂ w₂ q₂ := by
        intro k₁ k₂ hk w₁ w₂ q₁ q₂ hw hq'; subst hk
        rw [show w₁ = w₂ from funext hw, show q₁ = q₂ from funext fun j ↦ MooreInterval.ext (hq' j)]
      refine hcast_eq _ _ hcard _ _ _ _ (fun m ↦ ?_)
        (fun j ↦ by rw [castCube_apply_coe])
      simp only [restrictTuple_apply, coskeletalFace_apply]
      have h1 := (heB (Fin.cast (by omega) m)).symm
      have hcast_m : Fin.cast (by rw [Finset.card_map]) (Fin.cast (by omega) m) = m := Fin.ext rfl
      rw [hcast_m] at h1
      exact congrArg v h1

private theorem orderIsoOfFin_univ_map_val {n : ℕ}
    {C : Finset (Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1))} (hC : C.Nonempty) :
    let eU := (Finset.univ : Finset (Fin (n + 1))).orderIsoOfFin
      (k := ((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)
      (by have := (Finset.univ_nonempty (α := Fin (n + 1))).card_pos; omega)
    let D := C.map ⟨fun r ↦ (eU r).1, fun a b h ↦ eU.injective (Subtype.ext h)⟩
    ∀ (m : Fin ((D.card - 1) + 1)) (m' : Fin ((C.card - 1) + 1)), m.val = m'.val →
      (D.orderIsoOfFin (k := (D.card - 1) + 1)
        (by rw [Finset.card_map]; have := hC.card_pos; omega) m).1 =
        Fin.cast (by simp)
          ((C.orderIsoOfFin (k := (C.card - 1) + 1) (by have := hC.card_pos; omega) m').1) := by
  intro eU D m m' hm
  have hord := orderIsoOfFin_comp_map_block (B := (Finset.univ : Finset (Fin (n + 1))))
    Finset.univ_nonempty hC m'
  have h1 := orderIsoOfFin_univ_apply
    (by have := (Finset.univ_nonempty (α := Fin (n + 1))).card_pos; omega)
    ((C.orderIsoOfFin (k := (C.card - 1) + 1) (by have := hC.card_pos; omega) m').1)
  have hcm : m = Fin.cast (m := (D.card - 1) + 1) (by rw [Finset.card_map]) m' := Fin.ext hm
  rw [hcm]
  exact hord.symm.trans h1

/-- Every section of `Perm X μ → coSk X` extracts an `InfinitelyCoherentComm X μ` by taking the
top-dimensional cell on `Finset.univ` at every level `n`. -/
def PermSSTSection.toInfinitelyCoherentComm {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    [IsStrictlyAssociativeMul X μ] (S : PermSSTSection X μ) :
    InfinitelyCoherentComm X μ where
  simplex n v :=
    have hcard : n = (Finset.univ : Finset (Fin (n + 1))).card - 1 := by simp
    ⟨fun p ↦ (S.toSimplex n v).cell Finset.univ Finset.univ_nonempty (castCube hcard p),
      ((S.toSimplex n v).cell Finset.univ Finset.univ_nonempty).continuous.comp
        (continuous_castCube hcard)⟩
  zero_eq v p := by
    have hcard0 : 0 = (Finset.univ : Finset (Fin 1)).card - 1 := by simp
    change (S.toSimplex 0 v).cell Finset.univ Finset.univ_nonempty (castCube hcard0 p) = v 0
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; fin_cases x; simp
    have hce : ∀ (D₁ D₂ : Finset (Fin 1)) (hD : D₁ = D₂)
        (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty)
        (q₁ : MooreCube (D₁.card - 1)) (q₂ : MooreCube (D₂.card - 1)),
        (∀ j : Fin (D₁.card - 1), (q₁ j : ℝ) = (q₂ (Fin.cast (by rw [hD]) j) : ℝ)) →
        (S.toSimplex 0 v).cell D₁ h₁ q₁ = (S.toSimplex 0 v).cell D₂ h₂ q₂ := by
      intro D₁ D₂ hD h₁ h₂ q₁ q₂ hq; subst hD; congr 1; ext j; exact hq j
    rw [hce Finset.univ {0} huniv Finset.univ_nonempty (Finset.singleton_nonempty 0) _
      (fun j ↦ Fin.elim0 (Fin.cast (by simp) j)) (fun j ↦ Fin.elim0 (Fin.cast (by simp) j)),
      (S.toSimplex 0 v).singleton_eq 0, ← PermSimplex.proj, S.proj_toSimplex 0 v]
  facet_eq {n} F v p hp := by
    rw [facetEval_def]
    dsimp only [ContinuousMap.coe_mk]
    have hcard : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by simp
    have hstep : ∀ (k : ℕ) (hk : (Finset.univ : Finset (Fin (n + 1))).card - 1 = k)
        (G : PermFacet k) (q : MooreCube k) (hq : q ∈ G.closedRegion),
        (S.toSimplex n v).cell Finset.univ Finset.univ_nonempty (castCube hk.symm q) =
          mulList μ
            (G.1.attach.map fun ⟨C, hC⟩ ↦
              (S.toSimplex (C.card - 1)
                (restrictTuple (fun r : Fin (k + 1) ↦ v (Fin.cast (by omega) r))
                  (G.nonempty_of_mem hC))).cell
                Finset.univ Finset.univ_nonempty
                (castCube (by simp) (G.blockLocalPoint hC q hq)))
            (facet_attach_map_ne_nil G _) := by
      intro k hk G q hq
      subst hk
      rw [(S.toSimplex n v).facet_compat Finset.univ Finset.univ_nonempty G (castCube rfl q) hq]
      refine mulList_congr μ ?_ _
      refine List.ext_getElem (by simp only [List.length_map, List.length_attach])
        fun i hi₁ hi₂ ↦ ?_
      rw [getElem_map_attach_sst, getElem_map_attach_sst]
      dsimp only
      have hiG : i < G.1.length := by simpa only [List.length_map, List.length_attach] using hi₁
      rw [permSSTSection_cell_eq_top S v _ _ _]
      have hcast_top : ∀ (k₁ k₂ : ℕ) (hk' : k₁ = k₂)
          (w₁ : coskeletalSpace X k₁) (w₂ : coskeletalSpace X k₂)
          (q₁ : MooreCube ((Finset.univ : Finset (Fin (k₁ + 1))).card - 1))
          (q₂ : MooreCube ((Finset.univ : Finset (Fin (k₂ + 1))).card - 1)),
          (∀ m : Fin (k₁ + 1), w₁ m = w₂ (Fin.cast (by rw [hk']) m)) →
          (∀ j : Fin ((Finset.univ : Finset (Fin (k₁ + 1))).card - 1),
            (q₁ j : ℝ) = (q₂ (Fin.cast (by rw [hk']) j) : ℝ)) →
          (S.toSimplex k₁ w₁).cell Finset.univ Finset.univ_nonempty q₁ =
            (S.toSimplex k₂ w₂).cell Finset.univ Finset.univ_nonempty q₂ := by
        intro k₁ k₂ hk' w₁ w₂ q₁ q₂ hw hq'; subst hk'
        rw [show w₁ = w₂ from funext hw]; congr 1; ext j; exact hq' j
      refine hcast_top _ _ (by rw [Finset.card_map]) _ _ _ _ (fun m ↦ ?_) (fun j ↦ ?_)
      · simp only [restrictTuple_apply]
        exact congrArg v
          (orderIsoOfFin_univ_map_val (G.nonempty_of_mem (List.getElem_mem hiG)) m _ rfl)
      · refine Eq.trans (castCube_apply_coe _ _ _) (Eq.trans (castCube_apply_coe _ _ _) ?_)
        refine Eq.trans ?_ (castCube_apply_coe _ _ _).symm
        refine Eq.trans (coe_blockLocalPoint _ _ _ _ _) ?_
        refine Eq.trans ?_ (coe_blockLocalPoint _ _ _ _ _).symm
        have hjeq : ∀ (a b : Fin ((G.1[i]'hiG).card - 1)), a.val = b.val →
            (castCube rfl q (G.blockCoordIdx (List.getElem_mem hiG) a) : ℝ) -
              (G.leftCount (G.blockCoordIdx (List.getElem_mem hiG) a) : ℝ) =
            (q (G.blockCoordIdx (List.getElem_mem hiG) b) : ℝ) -
              (G.leftCount (G.blockCoordIdx (List.getElem_mem hiG) b) : ℝ) := by
          intro a b hab; cases Fin.ext hab; rw [castCube_apply_coe]; rfl
        exact hjeq _ _ rfl
    exact hstep n hcard F p hp

/-- **Characterization of infinitely coherent homotopy commutativity** (`main.tex`, Part II Finale
line 766): `InfinitelyCoherentComm X μ` is equivalent to `PermSSTSection X μ`, the type of
semi-simplicial sections of the canonical projection `Perm X μ → coSk X`. -/
def infinitelyCoherentCommEquivSection (X : Type u) [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] :
    InfinitelyCoherentComm X μ ≃ PermSSTSection X μ where
  toFun := InfinitelyCoherentComm.toSection
  invFun := PermSSTSection.toInfinitelyCoherentComm
  left_inv H := by
    cases H with
    | mk simplex zero_eq facet_eq =>
      simp only [InfinitelyCoherentComm.toSection, PermSSTSection.toInfinitelyCoherentComm,
        InfinitelyCoherentComm.mk.injEq]
      funext n v; ext p
      dsimp only [ContinuousMap.coe_mk]
      have hcard : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by simp
      have hcast_eq : ∀ (k : ℕ) (hk : k = n) (w : Fin (k + 1) → X) (q : MooreCube k),
          (∀ m : Fin (k + 1), w m = v (Fin.cast (by omega) m)) →
          (∀ j : Fin k, (q j : ℝ) = (p (Fin.cast hk j) : ℝ)) →
          simplex k w q = simplex n v p := by
        intro k hk w q hw hq'; subst hk
        rw [show w = v from funext hw, show q = p from funext fun j ↦ MooreInterval.ext (hq' j)]
      refine hcast_eq _ hcard _ _ (fun m ↦ ?_) (fun j ↦ by rw [castCube_apply_coe])
      rw [restrictTuple_apply, orderIsoOfFin_univ_apply]
  right_inv S := by
    cases S with
    | mk toSimplex proj_toSimplex face_toSimplex =>
      simp only [PermSSTSection.toInfinitelyCoherentComm, InfinitelyCoherentComm.toSection,
        PermSSTSection.mk.injEq]
      funext n v
      apply PermSimplex.ext
      · exact (proj_toSimplex n v).symm
      · intro B hB p
        let S₀ : PermSSTSection X μ := ⟨toSimplex, proj_toSimplex, face_toSimplex⟩
        exact (permSSTSection_cell_eq_top S₀ v B hB p).symm

/-- Canonical section of `Perm X (· * ·) → coSk X` for any commutative topological semigroup. -/
def commPermSSTSection (X : Type u) [TopologicalSpace X] [CommSemigroup X] [ContinuousMul X] :
    PermSSTSection X (· * ·) :=
  (commInfinitelyCoherentComm X).toSection

/-- Canonical non-constant section of `Perm ℝ leftProjMul → coSk ℝ` on the non-commutative
strictly associative topological semigroup `(ℝ, leftProjMul)`. -/
def leftProjPermSSTSection : PermSSTSection ℝ leftProjMul :=
  leftProjInfinitelyCoherentComm.toSection

end

end Papers.arxiv_2407_10891
