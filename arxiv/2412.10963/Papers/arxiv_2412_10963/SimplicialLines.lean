module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.Contextuality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Simplicial Lines and Cyclic Measurement Spaces

Formalizes outcome simplex constructors `deltaZMod0`/`deltaZMod1`, simplicial lines $L^{(k)}$,
cyclic measurement spaces $C_N$, and canonical line-to-cycle embeddings.

## Main declarations

- `Papers.arxiv_2412_10963.deltaZMod0`, `Papers.arxiv_2412_10963.deltaZMod1`: low-dimensional
  simplex constructors for $\Delta_{\mathbb{Z}_m}$.
- `Papers.arxiv_2412_10963.lineSSet`, `Papers.arxiv_2412_10963.lineVertex`,
  `Papers.arxiv_2412_10963.lineEdge`, `Papers.arxiv_2412_10963.lineDeltaHomEquiv`,
  `Papers.arxiv_2412_10963.lineSubIncl`, `Papers.arxiv_2412_10963.isConnectedSSet_lineSSet`,
  `Papers.arxiv_2412_10963.isFinitelyGeneratedSSet_lineSSet`,
  `Papers.arxiv_2412_10963.sDist_line_ext_edge`: simplicial lines $L^{(k)}$.
- `Papers.arxiv_2412_10963.cycleSSet`, `Papers.arxiv_2412_10963.cycleVertex`,
  `Papers.arxiv_2412_10963.cycleEdge`, `Papers.arxiv_2412_10963.cycleDeltaHomEquiv`,
  `Papers.arxiv_2412_10963.lineToCycleIncl`: cyclic measurement spaces $C_N$ and embeddings.

## Source correspondence

- Sections 2.1, 2.2, and 3.2 of `main.tex`
  (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite

/-! ### 1. Outcome Simplex Constructors and Simplicial Lines $L^{(k)}$ -/

/-- A $0$-simplex of $\Delta_{\mathbb{Z}_m}$ determined by a single value $a \in \mathbb{Z}_m$. -/
@[expose]
def deltaZMod0 {m : ℕ} (a : ZMod m) : (deltaZMod m) _⦋0⦌ :=
  fun _ ↦ a

/-- A $1$-simplex of $\Delta_{\mathbb{Z}_m}$ determined by a pair $(a, b) \in \mathbb{Z}_m^2$. -/
@[expose]
def deltaZMod1 {m : ℕ} (a b : ZMod m) : (deltaZMod m) _⦋1⦌ :=
  ![a, b]

@[simp, grind =]
theorem deltaZMod0_apply {m : ℕ} (a : ZMod m) (i : Fin 1) :
    deltaZMod0 a i = a := by rfl

@[simp, grind =]
theorem deltaZMod1_zero {m : ℕ} (a b : ZMod m) :
    deltaZMod1 a b 0 = a := by rfl

@[simp, grind =]
theorem deltaZMod1_one {m : ℕ} (a b : ZMod m) :
    deltaZMod1 a b 1 = b := by rfl

@[simp, grind =]
theorem deltaZMod1_δ_zero {m : ℕ} (a b : ZMod m) :
    (deltaZMod m).δ 0 (deltaZMod1 a b) = deltaZMod0 b :=
  funext fun i ↦ by fin_cases i; rfl

@[simp, grind =]
theorem deltaZMod1_δ_one {m : ℕ} (a b : ZMod m) :
    (deltaZMod m).δ 1 (deltaZMod1 a b) = deltaZMod0 a :=
  funext fun i ↦ by fin_cases i; rfl

/-- The simplicial line $L^{(k)}$ with $k$ edges glued linearly
$d_0(\sigma_r) = d_1(\sigma_{r+1})$, modeled as the subcomplex of $\Delta[k]$ whose $n$-simplices
are monotone maps $\alpha \colon [n] \to [k]$ of diameter at most $1$. -/
@[expose]
def lineSSet (k : ℕ) : SSet.{0} where
  obj m := { α : Fin (m.unop.len + 1) →o Fin (k + 1) //
    (α (Fin.last m.unop.len) : ℕ) ≤ (α 0 : ℕ) + 1 }
  map {m n} f := ↾fun ⟨α, hα⟩ ↦
    ⟨α.comp f.unop.toOrderHom,
      le_trans (α.monotone (Fin.le_last _))
        (le_trans hα (Nat.add_le_add_right (α.monotone (Fin.zero_le _)) 1))⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl)

/-- The $v$-th vertex of the simplicial line $L^{(k)}$. -/
def lineVertex (k : ℕ) (v : Fin (k + 1)) : (lineSSet k) _⦋0⦌ :=
  ⟨OrderHom.const (Fin 1) v, by simp⟩

/-- The $r$-th generating $1$-simplex $\sigma_r$ of the simplicial line $L^{(k)}$, running from
vertex $r$ to vertex $r + 1$. -/
def lineEdge (k : ℕ) (r : Fin k) : (lineSSet k) _⦋1⦌ :=
  ⟨⟨![r.castSucc, r.succ], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Fin.castSucc_le_succ]⟩,
    by change (r.succ : ℕ) ≤ (r.castSucc : ℕ) + 1; simp⟩

@[simp, grind =]
theorem lineVertex_val (k : ℕ) (v : Fin (k + 1)) (i : Fin 1) :
    (lineVertex k v).1 i = v := by rfl

@[simp, grind =]
theorem lineEdge_val_zero (k : ℕ) (r : Fin k) :
    (lineEdge k r).1 0 = r.castSucc := by rfl

@[simp, grind =]
theorem lineEdge_val_one (k : ℕ) (r : Fin k) :
    (lineEdge k r).1 1 = r.succ := by rfl

theorem lineVertex_injective (k : ℕ) : Function.Injective (lineVertex k) :=
  fun _ _ h ↦ congrArg (fun x : (lineSSet k) _⦋0⦌ ↦ x.1 0) h

theorem lineEdge_injective (k : ℕ) : Function.Injective (lineEdge k) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun x : (lineSSet k) _⦋1⦌ ↦ (x.1 0 : ℕ)) h)

/-- The $0$-th face of edge $\sigma_r$ in $L^{(k)}$ is vertex $r + 1$. -/
@[simp, grind =]
theorem lineEdge_δ_zero (k : ℕ) (r : Fin k) :
    (lineSSet k).δ 0 (lineEdge k r) = lineVertex k r.succ :=
  Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))

/-- The $1$-st face of edge $\sigma_r$ in $L^{(k)}$ is vertex $r$. -/
@[simp, grind =]
theorem lineEdge_δ_one (k : ℕ) (r : Fin k) :
    (lineSSet k).δ 1 (lineEdge k r) = lineVertex k r.castSucc :=
  Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))

/-- Consecutive edges of $L^{(k)}$ satisfy the gluing identity
$d_0(\sigma_r) = d_1(\sigma_{r+1})$. -/
theorem lineEdge_δ_zero_eq_δ_one (k : ℕ) (r : Fin k) (hr : r.val + 1 < k) :
    (lineSSet k).δ 0 (lineEdge k r) = (lineSSet k).δ 1 (lineEdge k ⟨r.val + 1, hr⟩) := by
  rw [lineEdge_δ_zero, lineEdge_δ_one]
  congr 1

private lemma lineSimplex_eq_map_vertex_or_edge {k n : ℕ} (x : (lineSSet k) _⦋n⦌) :
    (∃ v : Fin (k + 1), (lineSSet k).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        (lineVertex k v) = x) ∨
      (∃ (r : Fin k) (θ : ⦋n⦌ ⟶ ⦋1⦌), (lineSSet k).map θ.op (lineEdge k r) = x) := by
  rcases x with ⟨α, hα⟩
  have hα' : (α (Fin.last n) : ℕ) ≤ (α 0 : ℕ) + 1 := hα
  by_cases heq : α (Fin.last n) = α 0
  · exact Or.inl ⟨α 0, Subtype.ext (OrderHom.ext _ _ (funext fun i ↦
      le_antisymm (α.monotone (Fin.zero_le i)) (heq ▸ α.monotone (Fin.le_last i))))⟩
  · have hlt : (α 0 : ℕ) < (α (Fin.last n) : ℕ) :=
      lt_of_le_of_ne (α.monotone (Fin.zero_le _)) (fun h ↦ heq (Fin.ext h.symm))
    have hsucc : (α (Fin.last n) : ℕ) = (α 0 : ℕ) + 1 := by omega
    let r : Fin k := ⟨(α 0 : ℕ), by have := (α (Fin.last n)).isLt; omega⟩
    let θ : ⦋n⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if α i = α 0 then 0 else 1,
      fun i j hij ↦ by
        by_cases hi : α i = α 0
        · simp [hi]
        · have hj : α j ≠ α 0 := fun hj ↦
            hi (le_antisymm (hj ▸ α.monotone hij) (α.monotone (Fin.zero_le i)))
          simp [hi, hj]⟩
    refine Or.inr ⟨r, θ, Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))⟩
    change ((lineEdge k r).1 (if α i = α 0 then 0 else 1) : ℕ) = (α i : ℕ)
    split_ifs with hi
    · simp [r, hi]
    · have : (α 0 : ℕ) ≤ (α i : ℕ) := α.monotone (Fin.zero_le i)
      have : (α i : ℕ) ≤ (α (Fin.last n) : ℕ) := α.monotone (Fin.le_last i)
      have : (α i : ℕ) ≠ (α 0 : ℕ) := fun h ↦ hi (Fin.ext h)
      change (r.succ : ℕ) = (α i : ℕ); simp only [Fin.val_succ, r]; omega

/-- Every simplicial line $L^{(k)}$ is finitely generated. -/
theorem isFinitelyGeneratedSSet_lineSSet (k : ℕ) :
    IsFinitelyGeneratedSSet (lineSSet k) := by
  classical
  rw [isFinitelyGeneratedSSet_iff]
  let G : Finset (Σ d : ℕ, (lineSSet k) _⦋d⦌) :=
    (Finset.univ.image fun v : Fin (k + 1) ↦ (⟨0, lineVertex k v⟩ : Σ d, (lineSSet k) _⦋d⦌)) ∪
      (Finset.univ.image fun r : Fin k ↦ (⟨1, lineEdge k r⟩ : Σ d, (lineSSet k) _⦋d⦌))
  refine ⟨G, fun n x ↦ ?_⟩
  rcases lineSimplex_eq_map_vertex_or_edge x with ⟨v, hv⟩ | ⟨r, θ, hr⟩
  · exact ⟨⟨0, lineVertex k v⟩,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
      SimplexCategory.const ⦋n⦌ ⦋0⦌ 0, hv⟩
  · exact ⟨⟨1, lineEdge k r⟩,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)), θ, hr⟩

private lemma isLineChain_reverse {X : SSet.{0}} {k : ℕ}
    {σ : Fin k → X _⦋1⦌} {dir : Fin k → Fin 2} (h : IsLineChain X σ dir) :
    IsLineChain X (fun i : Fin k ↦ σ ⟨k - 1 - i.val, by have := i.isLt; omega⟩)
      (fun i : Fin k ↦ 1 - dir ⟨k - 1 - i.val, by have := i.isLt; omega⟩) := by
  rw [isLineChain_iff] at h ⊢
  refine ⟨fun i j hij ↦ Fin.ext ?_, fun r hr ↦ ?_⟩
  · have hval := congrArg Fin.val (h.1 hij); dsimp at hval
    have := i.isLt; have := j.isLt; omega
  · have hsub : (1 : Fin 2) - (1 - dir ⟨k - 1 - (r.val + 1), by omega⟩) =
        dir ⟨k - 1 - (r.val + 1), by omega⟩ := by
      generalize dir ⟨k - 1 - (r.val + 1), by omega⟩ = d; fin_cases d <;> rfl
    rw [hsub]
    have heq : (⟨k - 1 - r.val, by omega⟩ : Fin k) = ⟨(k - 1 - (r.val + 1)) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq]; exact (h.2 ⟨k - 1 - (r.val + 1), by omega⟩ (by dsimp; omega)).symm

/-- Every simplicial line $L^{(k)}$ is connected. -/
theorem isConnectedSSet_lineSSet (k : ℕ) :
    IsConnectedSSet (lineSSet k) := by
  rw [isConnectedSSet_iff]
  refine ⟨⟨lineVertex k 0⟩, fun u v ↦ ?_⟩
  have hu : u = lineVertex k (u.1 0) :=
    Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))
  have hv : v = lineVertex k (v.1 0) :=
    Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))
  have hlt_chain : ∀ a b : Fin (k + 1), (a : ℕ) < (b : ℕ) →
      ∃ (len : ℕ) (hlen : 0 < len) (σ : Fin len → (lineSSet k) _⦋1⦌) (dir : Fin len → Fin 2),
        IsLineChain (lineSSet k) σ dir ∧
          lineVertex k a = (lineSSet k).δ (1 - dir ⟨0, hlen⟩) (σ ⟨0, hlen⟩) ∧
          lineVertex k b = (lineSSet k).δ (dir ⟨len - 1, Nat.sub_lt hlen Nat.one_pos⟩)
            (σ ⟨len - 1, Nat.sub_lt hlen Nat.one_pos⟩) := fun a b hab ↦ by
    let len := (b : ℕ) - (a : ℕ)
    have hlen : 0 < len := Nat.sub_pos_of_lt hab
    let σ : Fin len → (lineSSet k) _⦋1⦌ := fun i ↦
      lineEdge k ⟨(a : ℕ) + i.val, by have := b.isLt; omega⟩
    refine ⟨len, hlen, σ, fun _ ↦ 0, ?_, ?_, ?_⟩
    · rw [isLineChain_iff]
      refine ⟨fun i j hij ↦ Fin.ext ?_, fun r hr ↦ ?_⟩
      · have h0 := congrArg (fun x : (lineSSet k) _⦋1⦌ ↦ (x.1 0 : ℕ)) hij
        change (a : ℕ) + i.val = (a : ℕ) + j.val at h0; omega
      · change (lineSSet k).δ 0 (σ r) = (lineSSet k).δ 1 (σ ⟨r.val + 1, hr⟩)
        simp only [σ, lineEdge_δ_zero, lineEdge_δ_one]
        exact congrArg (lineVertex k)
          (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    · change lineVertex k a = (lineSSet k).δ 1 (σ ⟨0, hlen⟩)
      simp only [σ, lineEdge_δ_one]; exact congrArg (lineVertex k) (Fin.ext (by simp))
    · change lineVertex k b = (lineSSet k).δ 0 (σ ⟨len - 1, Nat.sub_lt hlen Nat.one_pos⟩)
      simp only [σ, lineEdge_δ_zero]
      exact congrArg (lineVertex k) (Fin.ext (by simp only [Fin.val_succ, len]; omega))
  rcases lt_trichotomy (u.1 0 : ℕ) (v.1 0 : ℕ) with hlt | heq | hgt
  · right; obtain ⟨len, hlen, σ, dir, hc, h0, h1⟩ := hlt_chain (u.1 0) (v.1 0) hlt
    exact ⟨len, hlen, σ, dir, hc, hu.trans h0, hv.trans h1⟩
  · exact Or.inl (by rw [hu, hv, Fin.ext heq])
  · right; obtain ⟨len, hlen, σ, dir, hc, h0, h1⟩ := hlt_chain (v.1 0) (u.1 0) hgt
    refine ⟨len, hlen, _, _, isLineChain_reverse hc, ?_, ?_⟩
    · have hsub : (1 : Fin 2) - (1 - dir ⟨len - 1 - 0, by omega⟩) =
          dir ⟨len - 1, Nat.sub_lt hlen Nat.one_pos⟩ := by
        have heq : (⟨len - 1 - 0, by omega⟩ : Fin len) = ⟨len - 1, Nat.sub_lt hlen Nat.one_pos⟩ :=
          Fin.ext (by simp)
        rw [heq]; generalize dir ⟨len - 1, Nat.sub_lt hlen Nat.one_pos⟩ = d; fin_cases d <;> rfl
      rw [hsub]; exact hu.trans h1
    · have heq : (⟨len - 1 - (len - 1), by omega⟩ : Fin len) = ⟨0, hlen⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only; rw [heq]; exact hv.trans h0

/-- Two simplicial distributions on $L^{(k)}$ ($k \ge 1$) are equal if they agree on all
generating edges $\sigma_r$. -/
theorem sDist_line_ext_edge {k : ℕ} [NeZero k] {Y : SSet.{0}} {p q : sDist (lineSSet k) Y}
    (h : ∀ r : Fin k, p.app (op ⦋1⦌) (lineEdge k r) = q.app (op ⦋1⦌) (lineEdge k r)) : p = q := by
  have hv : ∀ v : Fin (k + 1),
      p.app (op ⦋0⦌) (lineVertex k v) = q.app (op ⦋0⦌) (lineVertex k v) := fun v ↦ by
    by_cases hv0 : v.val = 0
    · have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      have hv_eq : lineVertex k v = (lineSSet k).δ 1 (lineEdge k ⟨0, hk⟩) := by
        rw [lineEdge_δ_one]; congr 1; exact Fin.ext hv0
      rw [hv_eq, sDist.app_δ, sDist.app_δ, h ⟨0, hk⟩]
    · have hr : v.val - 1 < k := by omega
      have hv_eq : lineVertex k v = (lineSSet k).δ 0 (lineEdge k ⟨v.val - 1, hr⟩) := by
        rw [lineEdge_δ_zero]; congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hv_eq, sDist.app_δ, sDist.app_δ, h ⟨v.val - 1, hr⟩]
  apply sDist.ext; intro n x
  rcases lineSimplex_eq_map_vertex_or_edge x with ⟨v, rfl⟩ | ⟨r, θ, rfl⟩
  · rw [p.app_map, q.app_map, hv v]
  · rw [p.app_map, q.app_map, h r]

/-- Simplicial maps $L^{(k)} \to \Delta_{\mathbb{Z}_m}$ correspond bijectively to vertex
assignments $\mathrm{Fin}(k + 1) \to \mathbb{Z}_m$. -/
def lineDeltaHomEquiv (k m : ℕ) : (lineSSet k ⟶ deltaZMod m) ≃ (Fin (k + 1) → ZMod m) where
  toFun φ v := φ.app (op ⦋0⦌) (lineVertex k v) 0
  invFun f := { app := fun _ ↦ ↾fun x i ↦ f (x.1 i), naturality := fun _ _ _ ↦ rfl }
  left_inv φ := by
    apply SSet.hom_ext; intro d
    induction d using Opposite.rec with
    | op d =>
      induction d using SimplexCategory.rec with
      | _ n =>
        refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦ ?_
        have h0 := congrFun (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) 0
        have hx : (lineSSet k).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x =
            lineVertex k (x.1 i) :=
          Subtype.ext (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j; rfl))
        rwa [hx] at h0
  right_inv _ := funext fun _ ↦ rfl

@[simp, grind =]
theorem lineDeltaHomEquiv_apply (k m : ℕ) (φ : lineSSet k ⟶ deltaZMod m) (v : Fin (k + 1)) :
    lineDeltaHomEquiv k m φ v = φ.app (op ⦋0⦌) (lineVertex k v) 0 := by rfl

@[simp, grind =]
theorem lineDeltaHomEquiv_symm_app_vertex (k m : ℕ) (f : Fin (k + 1) → ZMod m) (v : Fin (k + 1)) :
    ((lineDeltaHomEquiv k m).symm f).app (op ⦋0⦌) (lineVertex k v) = deltaZMod0 (f v) := by rfl

@[simp, grind =]
theorem lineDeltaHomEquiv_symm_app_edge (k m : ℕ) (f : Fin (k + 1) → ZMod m) (r : Fin k) :
    ((lineDeltaHomEquiv k m).symm f).app (op ⦋1⦌) (lineEdge k r) =
      deltaZMod1 (f r.castSucc) (f r.succ) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- Canonical inclusion $L^{(l)} \hookrightarrow L^{(k)}$ shifting vertices by `offset`. -/
def lineSubIncl {l k : ℕ} (offset : ℕ) (h : offset + l ≤ k) : lineSSet l ⟶ lineSSet k where
  app _ := ↾fun ⟨α, hα⟩ ↦
    ⟨⟨fun i ↦ ⟨offset + (α i : ℕ), by have := (α i).isLt; omega⟩,
        fun _ _ hij ↦ Nat.add_le_add_left (α.monotone hij) offset⟩,
      by change offset + (α (Fin.last _) : ℕ) ≤ offset + (α 0 : ℕ) + 1; omega⟩
  naturality _ _ _ := rfl

@[simp, grind =]
theorem lineSubIncl_vertex {l k : ℕ} (offset : ℕ) (h : offset + l ≤ k) (v : Fin (l + 1)) :
    (lineSubIncl offset h).app (op ⦋0⦌) (lineVertex l v) =
      lineVertex k ⟨offset + v.val, by omega⟩ :=
  Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))

@[simp, grind =]
theorem lineSubIncl_edge {l k : ℕ} (offset : ℕ) (h : offset + l ≤ k) (r : Fin l) :
    (lineSubIncl offset h).app (op ⦋1⦌) (lineEdge l r) =
      lineEdge k ⟨offset + r.val, by omega⟩ :=
  Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))

/-- Every sub-line inclusion `lineSubIncl` is a monomorphism in `SSet`. -/
theorem mono_lineSubIncl {l k : ℕ} (offset : ℕ) (h : offset + l ≤ k) :
    Mono (lineSubIncl offset h) := by
  rw [NatTrans.mono_iff_mono_app]; intro m; rw [mono_iff_injective]
  intro ⟨α, _⟩ ⟨β, _⟩ heq
  apply Subtype.ext; refine OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_)
  have hi := congrArg (fun x : (lineSSet k).obj m ↦ (x.1 i : ℕ)) heq
  change offset + (α i : ℕ) = offset + (β i : ℕ) at hi
  change (α i : ℕ) = (β i : ℕ); omega

/-! ### 2. Cyclic Measurement Spaces $C_N$ and the CHSH Scenario -/

/-- An $n$-simplex of the $N$-cycle simplicial set $C_N$: either a degenerate vertex
`vertex v`, or a non-constant monotone map `α : [n] → [1]` lying over edge `e : ZMod N`
connecting vertex `e` to vertex `e + 1`. -/
inductive CycleSimplex (N : ℕ) [NeZero N] (n : ℕ) : Type
  | vertex (v : ZMod N)
  | edge (e : ZMod N) (α : Fin (n + 1) →o Fin 2) (h0 : α 0 = 0) (hlast : α (Fin.last n) = 1)

namespace CycleSimplex

/-- Simplicial operator action on `CycleSimplex N`. -/
@[expose]
def map {N : ℕ} [NeZero N] {m n : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : CycleSimplex N m → CycleSimplex N n
  | .vertex v => .vertex v
  | .edge e α _ _ =>
    let β : Fin (n + 1) →o Fin 2 := α.comp f.toOrderHom
    if hβlast : β (Fin.last n) = 0 then .vertex e
    else if hβ0 : β 0 = 1 then .vertex (e + 1)
    else .edge e β (Fin.ext (by have := (β 0).isLt; omega))
      (Fin.ext (by have := (β (Fin.last n)).isLt; omega))

theorem map_id {N : ℕ} [NeZero N] (n : ℕ) (x : CycleSimplex N n) : map (𝟙 ⦋n⦌) x = x := by
  cases x with | vertex _ => rfl | edge e α h0 hlast => simp [map, h0, hlast]

theorem map_comp {N : ℕ} [NeZero N] {k n m : ℕ}
    (g : ⦋k⦌ ⟶ ⦋n⦌) (f : ⦋n⦌ ⟶ ⦋m⦌) (x : CycleSimplex N m) :
    map (g ≫ f) x = map g (map f x) := by
  cases x with
  | vertex _ => rfl
  | edge e α _ _ =>
    dsimp only [map]
    by_cases hfl : α (f.toOrderHom (Fin.last n)) = 0
    · have hgl : α (f.toOrderHom (g.toOrderHom (Fin.last k))) = 0 :=
        le_antisymm (hfl ▸ α.monotone (f.toOrderHom.monotone (Fin.le_last _))) (Fin.zero_le _)
      simp only [OrderHom.comp_coe, Function.comp_apply, SimplexCategory.comp_toOrderHom, hfl, hgl,
        ↓reduceDIte]
    · by_cases hf0 : α (f.toOrderHom 0) = 1
      · have hg0 : α (f.toOrderHom (g.toOrderHom 0)) = 1 := by
          have hle : (1 : Fin 2) ≤ α (f.toOrderHom (g.toOrderHom 0)) :=
            hf0 ▸ α.monotone (f.toOrderHom.monotone (Fin.zero_le _))
          have : 1 ≤ (α (f.toOrderHom (g.toOrderHom 0)) : ℕ) := Fin.le_def.1 hle
          have := (α (f.toOrderHom (g.toOrderHom 0))).isLt; exact Fin.ext (by omega)
        have hgl : α (f.toOrderHom (g.toOrderHom (Fin.last k))) ≠ 0 := fun h0 ↦ absurd
          (hg0 ▸ h0 ▸ α.monotone (f.toOrderHom.monotone (g.toOrderHom.monotone (Fin.zero_le _))) :
            (1 : Fin 2) ≤ 0) (by decide)
        simp only [OrderHom.comp_coe, Function.comp_apply, SimplexCategory.comp_toOrderHom, hfl,
          hf0, hg0, hgl, ↓reduceDIte]
      · simp only [OrderHom.comp_coe, Function.comp_apply, SimplexCategory.comp_toOrderHom, hfl,
          hf0, ↓reduceDIte]; rfl

end CycleSimplex

@[simp]
theorem CycleSimplex.map_edge {N : ℕ} [NeZero N] {m n : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (e : ZMod N)
    (α : Fin (m + 1) →o Fin 2) (h0 : α 0 = 0) (hlast : α (Fin.last m) = 1) :
    CycleSimplex.map f (.edge e α h0 hlast) =
      let β : Fin (n + 1) →o Fin 2 := α.comp f.toOrderHom
      if hβlast : β (Fin.last n) = 0 then .vertex e
      else if hβ0 : β 0 = 1 then .vertex (e + 1)
      else .edge e β (Fin.ext (by have := (β 0).isLt; omega))
        (Fin.ext (by have := (β (Fin.last n)).isLt; omega)) := by rfl

/-- The canonical $N$-cycle simplicial set $C_N$ generated by $N$ edges $\sigma_e$ ($e \in
\mathbb{Z}_N$) glued cyclically by $d_0(\sigma_e) = d_1(\sigma_{e+1})$. -/
@[expose]
def cycleSSet (N : ℕ) [NeZero N] : SSet.{0} where
  obj m := CycleSimplex N m.unop.len
  map f := ↾CycleSimplex.map f.unop
  map_id m := ConcreteCategory.hom_ext _ _ (CycleSimplex.map_id m.unop.len)
  map_comp f g := ConcreteCategory.hom_ext _ _ (CycleSimplex.map_comp g.unop f.unop)

/-- The $e$-th vertex of the $N$-cycle simplicial set $C_N$. -/
@[expose]
def cycleVertex (N : ℕ) [NeZero N] (e : ZMod N) : (cycleSSet N) _⦋0⦌ := .vertex e

/-- The $e$-th generating $1$-simplex $\sigma_e$ of the $N$-cycle simplicial set $C_N$, connecting
vertex $e$ ($d_1$) to vertex $e + 1$ ($d_0$). -/
@[expose]
def cycleEdge (N : ℕ) [NeZero N] (e : ZMod N) : (cycleSSet N) _⦋1⦌ := .edge e OrderHom.id rfl rfl

theorem cycleEdge_def (N : ℕ) [NeZero N] (e : ZMod N) :
    cycleEdge N e = .edge e OrderHom.id rfl rfl := by rfl

theorem cycleVertex_injective (N : ℕ) [NeZero N] : Function.Injective (cycleVertex N) := by
  intro _ _ h; cases h; rfl

theorem cycleEdge_injective (N : ℕ) [NeZero N] : Function.Injective (cycleEdge N) := by
  intro _ _ h; cases h; rfl

/-- Face identity $d_0(\sigma_e) = v_{e + 1}$ in $C_N$. -/
@[simp, grind =]
theorem cycleEdge_δ_zero (N : ℕ) [NeZero N] (e : ZMod N) :
    (cycleSSet N).δ 0 (cycleEdge N e) = cycleVertex N (e + 1) := by rfl

/-- Face identity $d_1(\sigma_e) = v_e$ in $C_N$. -/
@[simp, grind =]
theorem cycleEdge_δ_one (N : ℕ) [NeZero N] (e : ZMod N) :
    (cycleSSet N).δ 1 (cycleEdge N e) = cycleVertex N e := by rfl

/-- Cyclic gluing identity $d_0(\sigma_e) = d_1(\sigma_{e + 1})$ in $C_N$. -/
theorem cycleEdge_δ_zero_eq_δ_one (N : ℕ) [NeZero N] (e : ZMod N) :
    (cycleSSet N).δ 0 (cycleEdge N e) = (cycleSSet N).δ 1 (cycleEdge N (e + 1)) := by
  rw [cycleEdge_δ_zero, cycleEdge_δ_one]

private lemma cycleSimplex_eq_map_edge {N : ℕ} [NeZero N] {n : ℕ} (x : (cycleSSet N) _⦋n⦌) :
    ∃ (e : ZMod N) (θ : ⦋n⦌ ⟶ ⦋1⦌), (cycleSSet N).map θ.op (cycleEdge N e) = x := by
  cases x with
  | vertex v =>
    refine ⟨v, SimplexCategory.const ⦋n⦌ ⦋1⦌ 0, ?_⟩
    change CycleSimplex.map (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) (.edge v OrderHom.id rfl rfl) =
      .vertex v; simp [CycleSimplex.map]
  | edge e α h0 hlast =>
    refine ⟨e, SimplexCategory.Hom.mk α, ?_⟩
    change CycleSimplex.map (SimplexCategory.Hom.mk α) (.edge e OrderHom.id rfl rfl) =
      .edge e α h0 hlast
    have hcomp : (OrderHom.id : Fin 2 →o Fin 2).comp α = α := OrderHom.ext _ _ rfl
    simp [CycleSimplex.map, hcomp, h0, hlast]

/-- Every $N$-cycle $C_N$ is finitely generated by its $N$ edges. -/
theorem isFinitelyGeneratedSSet_cycleSSet (N : ℕ) [NeZero N] :
    IsFinitelyGeneratedSSet (cycleSSet N) := by
  classical
  rw [isFinitelyGeneratedSSet_iff]
  refine ⟨Finset.univ.image fun e : ZMod N ↦ (⟨1, cycleEdge N e⟩ : Σ d, (cycleSSet N) _⦋d⦌),
    fun n x ↦ ?_⟩
  rcases cycleSimplex_eq_map_edge x with ⟨e, θ, hθ⟩
  exact ⟨⟨1, cycleEdge N e⟩, Finset.mem_image_of_mem _ (Finset.mem_univ e), θ, hθ⟩

/-- Every $N$-cycle $C_N$ is connected. -/
theorem isConnectedSSet_cycleSSet (N : ℕ) [NeZero N] : IsConnectedSSet (cycleSSet N) := by
  rw [isConnectedSSet_iff]
  refine ⟨⟨cycleVertex N 0⟩, fun u v ↦ ?_⟩
  cases u with
  | edge _ _ h0 hlast => exact absurd (h0.symm.trans hlast) (by decide)
  | vertex u =>
    cases v with
    | edge _ _ h0 hlast => exact absurd (h0.symm.trans hlast) (by decide)
    | vertex v =>
      by_cases huv : u = v
      · exact Or.inl (by subst huv; rfl)
      · right
        let d : ℕ := (v - u).val
        have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
          (sub_ne_zero.2 (Ne.symm huv)) ((ZMod.val_eq_zero _).1 h0)
        have hd_lt : d < N := ZMod.val_lt (v - u)
        let σ : Fin d → (cycleSSet N) _⦋1⦌ := fun i ↦ cycleEdge N (u + (i.val : ZMod N))
        refine ⟨d, hd_pos, σ, fun _ ↦ 0, ?_, ?_, ?_⟩
        · rw [isLineChain_iff]
          refine ⟨fun i j hij ↦ Fin.ext ?_, fun r hr ↦ ?_⟩
          · have hv := congrArg ZMod.val (add_left_cancel (cycleEdge_injective N hij))
            rwa [ZMod.val_natCast_of_lt (lt_trans i.isLt hd_lt),
              ZMod.val_natCast_of_lt (lt_trans j.isLt hd_lt)] at hv
          · change (cycleSSet N).δ 0 (σ r) = (cycleSSet N).δ 1 (σ ⟨r.val + 1, hr⟩)
            simp only [σ, cycleEdge_δ_zero, cycleEdge_δ_one]; congr 1; push_cast; ring
        · change CycleSimplex.vertex u = (cycleSSet N).δ 1 (σ ⟨0, hd_pos⟩); simp [σ, cycleVertex]
        · change CycleSimplex.vertex v =
            (cycleSSet N).δ 0 (σ ⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩)
          simp only [σ, cycleEdge_δ_zero, cycleVertex]; congr 1
          calc v = u + (v - u) := by ring
            _ = u + (d : ZMod N) := by rw [ZMod.natCast_zmod_val]
            _ = u + ((d - 1 : ℕ) : ZMod N) + 1 := by
              rw [← Nat.sub_add_cancel hd_pos]; push_cast; ring

/-- Two simplicial distributions on $C_N$ are equal if they agree on all generating edges
$\sigma_e$. -/
theorem sDist_cycle_ext_edge {N : ℕ} [NeZero N] {Y : SSet.{0}} {p q : sDist (cycleSSet N) Y}
    (h : ∀ e : ZMod N, p.app (op ⦋1⦌) (cycleEdge N e) = q.app (op ⦋1⦌) (cycleEdge N e)) :
    p = q := by
  apply sDist.ext; intro n x
  rcases cycleSimplex_eq_map_edge x with ⟨e, θ, rfl⟩
  rw [p.app_map, q.app_map, h e]

/-- Simplicial maps $C_N \to \Delta_{\mathbb{Z}_m}$ correspond bijectively to vertex assignments
$\mathbb{Z}_N \to \mathbb{Z}_m$. -/
def cycleDeltaHomEquiv (N : ℕ) [NeZero N] (m : ℕ) :
    (cycleSSet N ⟶ deltaZMod m) ≃ (ZMod N → ZMod m) where
  toFun φ e := φ.app (op ⦋0⦌) (cycleVertex N e) 0
  invFun f :=
    { app := fun _ ↦ ↾fun x i ↦
        match x with | .vertex v => f v | .edge e α _ _ => if α i = 0 then f e else f (e + 1)
      naturality := fun m₁ m₂ g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦ by
        cases x with
        | vertex v => rfl
        | edge e α h0 hlast =>
          change (match CycleSimplex.map g.unop (.edge e α h0 hlast) with
              | .vertex v => f v
              | .edge e' α' _ _ => if α' i = 0 then f e' else f (e' + 1)) =
            if α (g.unop.toOrderHom i) = 0 then f e else f (e + 1)
          simp only [CycleSimplex.map, OrderHom.comp_coe, Function.comp_apply]
          by_cases h1 : α (g.unop.toOrderHom (Fin.last m₂.unop.len)) = 0
          · have hi0 : α (g.unop.toOrderHom i) = 0 :=
              le_antisymm (h1 ▸ α.monotone (g.unop.toOrderHom.monotone (Fin.le_last i)))
                (Fin.zero_le _)
            simp only [h1, ↓reduceDIte, hi0, ↓reduceIte]
          · by_cases h2 : α (g.unop.toOrderHom 0) = 1
            · have hi1 : α (g.unop.toOrderHom i) ≠ 0 := fun hz ↦ absurd
                (hz ▸ h2 ▸ α.monotone (g.unop.toOrderHom.monotone (Fin.zero_le i)) :
                  (1 : Fin 2) ≤ 0) (by decide)
              simp only [h1, h2, ↓reduceDIte, hi1, ↓reduceIte]
            · simp only [h1, h2, ↓reduceDIte]; rfl }
  left_inv φ := by
    apply SSet.hom_ext; intro d
    induction d using Opposite.rec with
    | op d =>
      induction d using SimplexCategory.rec with
      | _ n =>
        refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦ ?_
        have h0 := congrFun (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) 0
        change φ.app (op ⦋0⦌) ((cycleSSet N).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) 0 =
          φ.app (op ⦋n⦌) x i at h0
        cases x with
        | vertex v => exact h0
        | edge e α h0α hlastα =>
          have hmap : (cycleSSet N).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
              (.edge e α h0α hlastα) =
              if α i = 0 then cycleVertex N e else cycleVertex N (e + 1) := by
            change CycleSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (.edge e α h0α hlastα) = _
            dsimp only [CycleSimplex.map]
            by_cases hi : α i = 0
            · simp [hi, cycleVertex]
            · have hi1 : α i = 1 := by generalize α i = b at hi ⊢; fin_cases b <;> simp_all
              simp [hi1, cycleVertex]
          rw [hmap] at h0
          change (if α i = 0 then φ.app (op ⦋0⦌) (cycleVertex N e) 0
            else φ.app (op ⦋0⦌) (cycleVertex N (e + 1)) 0) = _
          by_cases hi : α i = 0 <;> simpa [hi] using h0
  right_inv _ := funext fun _ ↦ rfl

@[simp, grind =]
theorem cycleDeltaHomEquiv_apply (N : ℕ) [NeZero N] (m : ℕ)
    (φ : cycleSSet N ⟶ deltaZMod m) (e : ZMod N) :
    cycleDeltaHomEquiv N m φ e = φ.app (op ⦋0⦌) (cycleVertex N e) 0 := by rfl

@[simp, grind =]
theorem cycleDeltaHomEquiv_symm_app_vertex (N : ℕ) [NeZero N] (m : ℕ)
    (f : ZMod N → ZMod m) (e : ZMod N) :
    ((cycleDeltaHomEquiv N m).symm f).app (op ⦋0⦌) (cycleVertex N e) = deltaZMod0 (f e) := by rfl

@[simp, grind =]
theorem cycleDeltaHomEquiv_symm_app_edge (N : ℕ) [NeZero N] (m : ℕ)
    (f : ZMod N → ZMod m) (e : ZMod N) :
    ((cycleDeltaHomEquiv N m).symm f).app (op ⦋1⦌) (cycleEdge N e) =
      deltaZMod1 (f e) (f (e + 1)) :=
  funext fun i ↦ by fin_cases i <;> rfl

private def lineToCycleOrd {k n : ℕ} (α : Fin (n + 1) →o Fin (k + 1)) : Fin (n + 1) →o Fin 2 where
  toFun i := if α i = α 0 then 0 else 1
  monotone' i j hij := by
    by_cases hi : α i = α 0
    · simp [hi]
    · have hj : α j ≠ α 0 := fun hj ↦
        hi (le_antisymm (hj ▸ α.monotone hij) (α.monotone (Fin.zero_le i)))
      simp [hi, hj]

private lemma lineToCycleOrd_apply {k n : ℕ} (α : Fin (n + 1) →o Fin (k + 1)) (i : Fin (n + 1)) :
    lineToCycleOrd α i = if α i = α 0 then 0 else 1 := rfl

private def lineToCycleApp {k N : ℕ} [NeZero N] {n : ℕ} (x : (lineSSet k) _⦋n⦌) :
    CycleSimplex N n :=
  if hconst : x.1 (Fin.last n) = x.1 0 then .vertex ((x.1 0 : ℕ) : ZMod N)
  else .edge ((x.1 0 : ℕ) : ZMod N) (lineToCycleOrd x.1)
    (by simp [lineToCycleOrd_apply]) (by simp [lineToCycleOrd_apply, hconst])

private lemma lineToCycleApp_map {k N : ℕ} [NeZero N] {m n : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌)
    (x : (lineSSet k) _⦋m⦌) :
    lineToCycleApp (N := N) ((lineSSet k).map g.op x) =
      CycleSimplex.map g (lineToCycleApp (N := N) x) := by
  have hx_le : (x.1 (Fin.last m) : ℕ) ≤ (x.1 0 : ℕ) + 1 := x.2
  have hmap_ord : ((lineSSet k).map g.op x).1 = x.1.comp g.toOrderHom := rfl
  dsimp only [lineToCycleApp]
  simp only [hmap_ord, OrderHom.comp_coe, Function.comp_apply]
  by_cases hconst : x.1 (Fin.last m) = x.1 0
  · have h0eq : x.1 (g.toOrderHom 0) = x.1 0 :=
      le_antisymm (hconst ▸ x.1.monotone (Fin.le_last _)) (x.1.monotone (Fin.zero_le _))
    have hconst' : x.1 (g.toOrderHom (Fin.last n)) = x.1 (g.toOrderHom 0) :=
      le_antisymm (le_trans (hconst ▸ x.1.monotone (Fin.le_last _)) (x.1.monotone (Fin.zero_le _)))
        (x.1.monotone (g.toOrderHom.monotone (Fin.zero_le _)))
    simp only [hconst, hconst', h0eq, ↓reduceDIte, CycleSimplex.map]
  · have hsucc : (x.1 (Fin.last m) : ℕ) = (x.1 0 : ℕ) + 1 := by
      have : (x.1 0 : ℕ) < (x.1 (Fin.last m) : ℕ) :=
        lt_of_le_of_ne (x.1.monotone (Fin.zero_le _)) (fun h ↦ hconst (Fin.ext h.symm))
      omega
    by_cases hgl : x.1 (g.toOrderHom (Fin.last n)) = x.1 0
    · have hg0 : x.1 (g.toOrderHom 0) = x.1 0 :=
        le_antisymm (hgl ▸ x.1.monotone (g.toOrderHom.monotone (Fin.zero_le _)))
          (x.1.monotone (Fin.zero_le _))
      have hconst' : x.1 (g.toOrderHom (Fin.last n)) = x.1 (g.toOrderHom 0) := hgl.trans hg0.symm
      simp only [hconst, hconst', ↓reduceDIte, CycleSimplex.map, OrderHom.comp_coe,
        Function.comp_apply, lineToCycleOrd_apply, hg0, ↓reduceIte]
    · by_cases hg0 : x.1 (g.toOrderHom 0) = x.1 0
      · simp only [hconst, hg0, hgl, ↓reduceDIte, CycleSimplex.map, OrderHom.comp_coe,
          Function.comp_apply, lineToCycleOrd_apply, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
        congr 1
        exact OrderHom.ext _ _ (funext fun i ↦ by
          simp only [OrderHom.comp_coe, Function.comp_apply, lineToCycleOrd_apply, hg0])
      · have hg0_val : (x.1 (g.toOrderHom 0) : ℕ) = (x.1 0 : ℕ) + 1 := by
          have : (x.1 0 : ℕ) ≤ (x.1 (g.toOrderHom 0) : ℕ) := x.1.monotone (Fin.zero_le _)
          have : (x.1 (g.toOrderHom 0) : ℕ) ≤ (x.1 (Fin.last m) : ℕ) := x.1.monotone (Fin.le_last _)
          have : (x.1 (g.toOrderHom 0) : ℕ) ≠ (x.1 0 : ℕ) := fun h ↦ hg0 (Fin.ext h)
          omega
        have hgl_val : (x.1 (g.toOrderHom (Fin.last n)) : ℕ) = (x.1 0 : ℕ) + 1 := by
          have : (x.1 (g.toOrderHom 0) : ℕ) ≤ (x.1 (g.toOrderHom (Fin.last n)) : ℕ) :=
            x.1.monotone (g.toOrderHom.monotone (Fin.zero_le _))
          have : (x.1 (g.toOrderHom (Fin.last n)) : ℕ) ≤ (x.1 (Fin.last m) : ℕ) :=
            x.1.monotone (Fin.le_last _)
          omega
        have hconst' : x.1 (g.toOrderHom (Fin.last n)) = x.1 (g.toOrderHom 0) :=
          Fin.ext (hgl_val.trans hg0_val.symm)
        simp only [hconst, hconst', ↓reduceDIte, CycleSimplex.map, OrderHom.comp_coe,
          Function.comp_apply, lineToCycleOrd_apply, hg0, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide]
        congr 1; rw [hg0_val]; push_cast; rfl

/-- Canonical inclusion of the line $L^{(k)}$ into the $N$-cycle $C_N$ for $k < N$, sending
vertex $v$ to $v \bmod N$ and edge $\sigma_r$ to $\sigma_r$. -/
def lineToCycleIncl {k N : ℕ} [NeZero N] (_hk : k < N) :
    lineSSet k ⟶ cycleSSet N where
  app m := ↾lineToCycleApp (k := k) (N := N) (n := m.unop.len)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦ lineToCycleApp_map g.unop x

@[simp, grind =]
theorem lineToCycleIncl_vertex {k N : ℕ} [NeZero N] (hk : k < N) (v : Fin (k + 1)) :
    (lineToCycleIncl hk).app (op ⦋0⦌) (lineVertex k v) = cycleVertex N (v.val : ZMod N) := by
  change lineToCycleApp (lineVertex k v) = CycleSimplex.vertex (v.val : ZMod N)
  simp [lineToCycleApp, lineVertex]

@[simp, grind =]
theorem lineToCycleIncl_edge {k N : ℕ} [NeZero N] (hk : k < N) (r : Fin k) :
    (lineToCycleIncl hk).app (op ⦋1⦌) (lineEdge k r) = cycleEdge N (r.val : ZMod N) := by
  have hne : r.succ ≠ r.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
  change lineToCycleApp (lineEdge k r) = CycleSimplex.edge (r.val : ZMod N) OrderHom.id rfl rfl
  dsimp only [lineToCycleApp]
  have hne' : (lineEdge k r).1 (Fin.last 1) ≠ (lineEdge k r).1 0 := hne
  simp only [hne', ↓reduceDIte]
  congr 1
  exact OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> simp [lineToCycleOrd_apply, hne])

theorem mono_lineToCycleIncl {k N : ℕ} [NeZero N] (hk : k < N) :
    Mono (lineToCycleIncl hk) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  induction m using Opposite.rec with
  | op m =>
    induction m using SimplexCategory.rec with
    | _ n =>
      rw [mono_iff_injective]
      intro x y heq
      apply Subtype.ext
      refine OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_)
      have h0 : (lineToCycleIncl hk).app (op ⦋0⦌) (lineVertex k (x.1 i)) =
          (lineToCycleIncl hk).app (op ⦋0⦌) (lineVertex k (y.1 i)) := by
        have hmk : ∀ z : (lineSSet k) _⦋n⦌,
            (lineSSet k).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op z = lineVertex k (z.1 i) :=
          fun _ ↦ Subtype.ext (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j; rfl))
        rw [← hmk x, ← hmk y, NatTrans.naturality_apply, NatTrans.naturality_apply, heq]
      rw [lineToCycleIncl_vertex, lineToCycleIncl_vertex] at h0
      have hv := congrArg ZMod.val (cycleVertex_injective N h0)
      rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (x.1 i).isLt hk),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (y.1 i).isLt hk)] at hv

end Papers.arxiv_2412_10963
