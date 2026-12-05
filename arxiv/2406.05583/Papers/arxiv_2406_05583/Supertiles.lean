module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Ismail Ozkaraca, "The Fibonacci
   Space-Filling Curve", arXiv:2406.05583 (v1), https://arxiv.org/abs/2406.05583v1. Original
   paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05583.FibonacciSubstitution

/-!
# Supertiles, Fibonacci Grid Words, and Supertile Decorations

Formalization of `k`-supertiles, the forgetful projection law `ψ ∘ ω^k = μ₂^k`, 1D Fibonacci
grid words and golden-integer coordinates, ordered `k`-supertile lists `omegaList`, concatenated
continuous supertile decorations `supertileDecoration`, and the induced total order
`supertileOrder` from Section 2.2 of `arXiv:2406.05583v1` (*The Fibonacci Space-Filling Curve*).

## Main declarations

* `Papers.arxiv_2406_05583.psi_comp_omega_supertile`.
* `Papers.arxiv_2406_05583.fibSubWord1`, `fibWord1`, `fibWord1_length_A`, `fibWord1_length_B`,
  `fibWidth1G`, `totalWidthG`, `fibGridOffsetsG`, `fibGridOffsets1`, `totalWidthG_fibWord1_A`,
  `totalWidthG_fibWord1_B`, `fibGridOffsetsG_strictMono`.
* `Papers.arxiv_2406_05583.omegaList`, `omegaStepList`, `omegaList_succ_eq_step`, `tileOfEntry`,
  `mem_omegaList_tiles_iff`, `omegaList_toFinset_tiles`, `omegaList_head_start`,
  `omegaList_last_end`, `omegaList_adj_chain`, `supertileDecoration`,
  `proposition_supertile_decoration`, `supertileIdx`, `supertileOrder`.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`):
  - Forgetful projection `ψ ∘ ω^k = μ₂^k` (`main.tex:2611-2618`): `psi_comp_omega_supertile`.
  - Proposition `proposition_supertile_decoration` (`main.tex:2694-2696`):
    `omegaList_head_start`, `omegaList_last_end`, `omegaList_adj_chain`,
    `supertileDecoration`, `proposition_supertile_decoration`.
  - Remark (`main.tex:2709-2718`): `supertileIdx`, `supertileOrder`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise

/-! ### 0. Internal helpers on `GoldenCoord` and `List` -/

private lemma gc_zero_add (x : GoldenCoord) : 0 + x = x :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_add_zero (x : GoldenCoord) : x + 0 = x :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_add_assoc (x y z : GoldenCoord) : (x + y) + z = x + (y + z) :=
  GoldenCoord.toReal_injective (by simp [add_assoc])

private lemma gc_mulPhi_zero : (0 : GoldenCoord).mulPhi = 0 :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_mulPhi_add (x y : GoldenCoord) : (x + y).mulPhi = x.mulPhi + y.mulPhi :=
  GoldenCoord.toReal_injective (by simp [add_mul])

private lemma gc_mulPhiPow_mulPhi (k : ℕ) (x : GoldenCoord) :
    x.mulPhi.mulPhiPow k = x.mulPhiPow (k + 1) := by
  apply GoldenCoord.toReal_injective
  simp only [GoldenCoord.toReal_mulPhiPow, GoldenCoord.toReal_mulPhi, pow_succ]
  ring

private lemma gc_mulPhiPow_add_arg (k : ℕ) (x y : GoldenCoord) :
    (x + y).mulPhiPow k = x.mulPhiPow k + y.mulPhiPow k :=
  GoldenCoord.toReal_injective (by simp [add_mul])

private lemma gc_phiPow_zero : GoldenCoord.phiPow 0 = 1 :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_phiPow_one : GoldenCoord.phiPow 1 = GoldenCoord.phi :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_phiPow_add_two (k : ℕ) :
    GoldenCoord.phiPow (k + 2) = GoldenCoord.phiPow (k + 1) + GoldenCoord.phiPow k := by
  apply GoldenCoord.toReal_injective
  have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
    simpa only [sq] using Real.goldenRatio_sq
  simp only [GoldenCoord.toReal_phiPow, GoldenCoord.toReal_add]
  nlinarith [pow_nonneg Real.goldenRatio_pos.le k,
    show Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * (Real.goldenRatio * Real.goldenRatio)
      from by ring,
    show Real.goldenRatio ^ (k + 1) = Real.goldenRatio ^ k * Real.goldenRatio from by ring]

private lemma head_flatMap {α β : Type*} (L : List β) (F : β → List α)
    (hL : L ≠ []) (hF : ∀ b ∈ L, F b ≠ []) (hLF : L.flatMap F ≠ []) :
    (L.flatMap F).head hLF = (F (L.head hL)).head (hF _ (List.head_mem hL)) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b bs => simp [List.head_append_of_ne_nil (hF b (by simp))]

private lemma getLast_flatMap {α β : Type*} (L : List β) (F : β → List α)
    (hL : L ≠ []) (hF : ∀ b ∈ L, F b ≠ []) (hLF : L.flatMap F ≠ []) :
    (L.flatMap F).getLast hLF = (F (L.getLast hL)).getLast (hF _ (List.getLast_mem hL)) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons b bs ih =>
    cases bs with
    | nil => simp
    | cons b' bs' =>
      have hF' : ∀ x ∈ b' :: bs', F x ≠ [] := fun x hx ↦ hF x (by simp [hx])
      have hflat : (b' :: bs').flatMap F ≠ [] := by
        simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
        exact fun h0 _ ↦ absurd h0 (hF' b' (by simp))
      have hflat' : F b' ++ bs'.flatMap F ≠ [] := by
        simpa only [List.flatMap_cons] using hflat
      have hget : ((b :: b' :: bs').flatMap F).getLast hLF =
          (F b' ++ bs'.flatMap F).getLast hflat' := by
        simp only [List.flatMap_cons]
        exact List.getLast_append_of_ne_nil (l := F b) _ hflat'
      have ih' := ih (by simp) hF' hflat
      simp only [List.flatMap_cons] at ih'
      rw [hget, ih']
      simp only [List.getLast_cons_cons]

private lemma flatMap_adj_prop {α β : Type*} (R : α → α → Prop)
    (L : List β) (F : β → List α) (hne : ∀ b ∈ L, F b ≠ [])
    (hinner : ∀ b ∈ L, ∀ i (hi : i + 1 < (F b).length), R (F b)[i] (F b)[i + 1])
    (hstep : ∀ j (hj : j + 1 < L.length),
      R ((F L[j]).getLast (hne _ (List.getElem_mem _)))
        ((F L[j + 1]).head (hne _ (List.getElem_mem _)))) :
    ∀ i (hi : i + 1 < (L.flatMap F).length), R (L.flatMap F)[i] (L.flatMap F)[i + 1] := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons b bs ih =>
    cases bs with
    | nil => intro i hi; simpa using hinner b (by simp) i (by simpa using hi)
    | cons b' bs' =>
      intro i hi
      have hb : F b ≠ [] := hne b (by simp)
      have hne' : ∀ x ∈ b' :: bs', F x ≠ [] := fun x hx ↦ hne x (by simp [hx])
      have hflat : (b' :: bs').flatMap F ≠ [] := by
        simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
        exact fun h0 _ ↦ absurd h0 (hne' b' (by simp))
      have hi' : i + 1 < (F b).length + ((b' :: bs').flatMap F).length := by
        simpa only [List.flatMap_cons, List.length_append] using hi
      simp only [show (b :: b' :: bs').flatMap F = F b ++ (b' :: bs').flatMap F from
        List.flatMap_cons]
      by_cases h1 : i + 1 < (F b).length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact hinner b (by simp) i h1
      · by_cases h2 : i + 1 = (F b).length
        · have hi0 : i = (F b).length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [h2, Nat.sub_self]
          have heqL : (F b)[i] = (F b).getLast hb := by
            rw [List.getLast_eq_getElem]; congr 1
          have heqR : ((b' :: bs').flatMap F)[0]'(List.length_pos_of_ne_nil hflat) =
              ((b' :: bs').flatMap F).head hflat := (List.head_eq_getElem hflat).symm
          rw [heqL, heqR, head_flatMap (b' :: bs') F (by simp) hne' hflat]
          exact hstep 0 (by simp)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hs : i + 1 - (F b).length = (i - (F b).length) + 1 := by omega
          simp only [hs]
          exact ih hne' (fun x hx ↦ hinner x (by simp [hx]))
            (fun j hj ↦ hstep (j + 1) (by simpa using hj)) (i - (F b).length) (by omega)

/-! ### 1. Forgetful `k`-supertile law `ψ ∘ ω^k = μ₂^k` -/

private lemma mapTileLabel_omegaSub_extend (q : Proto24) (x : EuclideanSpace ℝ (Fin 2)) :
    (mapTileLabel psiColor) '' ((omegaSub.extend ((protoTile q).translate x)).tiles :
        Set (EuclideanTile 2 Proto24)) =
      ((fibSub2.extend ((fibTile2 (psiColor q)).translate x)).tiles :
        Set (EuclideanTile 2 FibLabel2)) := by
  have hqω : protoTile q ∈ omegaSub.protoset := (mem_omegaSub_protoset_iff _).mpr ⟨q, rfl⟩
  have hqμ : fibTile2 (psiColor q) ∈ fibSub2.protoset :=
    (mem_fibSub2_protoset_iff _).mpr ⟨psiColor q, rfl⟩
  rw [omegaSub.extend_translate hqω x, fibSub2.extend_translate hqμ x,
    omegaSub_factor, fibSub2_factor]
  ext s
  simp only [Set.mem_image, Finset.mem_coe, TilePatch.mem_translate_tiles_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [mapTileLabel_translate]
    have hmem : mapTileLabel psiColor u ∈ (mapTileLabel psiColor) ''
        ((omegaSub.rule (protoTile q)).tiles : Set (EuclideanTile 2 Proto24)) := ⟨u, hu, rfl⟩
    rw [psi_comp_omega q] at hmem
    exact ⟨mapTileLabel psiColor u, hmem, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [← Finset.mem_coe, ← psi_comp_omega q] at hw
    rcases hw with ⟨u, hu, rfl⟩
    exact ⟨u.translate (Real.goldenRatio • x), ⟨u, hu, rfl⟩, mapTileLabel_translate _ _ _⟩

/-- Forgetful projection law `ψ ∘ ω^k = μ₂^k` on every `k`-supertile (`main.tex:2611-2618`). -/
theorem psi_comp_omega_supertile (k : ℕ) (p : Proto24) :
    (mapTileLabel psiColor) ''
        ((omegaSub.supertilePatch k (protoTile p)).tiles : Set (EuclideanTile 2 Proto24)) =
      ((fibSub2.supertilePatch k (fibTile2 (psiColor p))).tiles :
        Set (EuclideanTile 2 FibLabel2)) := by
  have hpω : protoTile p ∈ omegaSub.protoset := (mem_omegaSub_protoset_iff _).mpr ⟨p, rfl⟩
  have hpμ : fibTile2 (psiColor p) ∈ fibSub2.protoset :=
    (mem_fibSub2_protoset_iff _).mpr ⟨psiColor p, rfl⟩
  induction k with
  | zero => simp [mapTileLabel_protoTile]
  | succ k ih =>
    ext s
    simp only [Set.mem_image, Finset.mem_coe, omegaSub.mem_tiles_supertilePatch_succ hpω,
      fibSub2.mem_tiles_supertilePatch_succ hpμ]
    constructor
    · rintro ⟨r, ⟨t, ht, hr⟩, rfl⟩
      rcases omegaSub.tiles_supertilePatch_subset_translate k hpω ht with ⟨q', hq', x, rfl⟩
      rcases (mem_omegaSub_protoset_iff _).mp hq' with ⟨q, rfl⟩
      have hmt : (fibTile2 (psiColor q)).translate x ∈
          (fibSub2.supertilePatch k (fibTile2 (psiColor p))).tiles := by
        rw [← Finset.mem_coe, ← ih]
        exact ⟨_, ht, by rw [mapTileLabel_translate, mapTileLabel_protoTile]⟩
      refine ⟨(fibTile2 (psiColor q)).translate x, hmt, ?_⟩
      rw [← Finset.mem_coe, ← mapTileLabel_omegaSub_extend q x]
      exact ⟨r, hr, rfl⟩
    · rintro ⟨w, hw, hs⟩
      have hw' : w ∈ ((fibSub2.supertilePatch k (fibTile2 (psiColor p))).tiles :
          Set (EuclideanTile 2 FibLabel2)) := hw
      rw [← ih] at hw'
      rcases hw' with ⟨t, ht, rfl⟩
      rcases omegaSub.tiles_supertilePatch_subset_translate k hpω ht with ⟨q', hq', x, rfl⟩
      rcases (mem_omegaSub_protoset_iff _).mp hq' with ⟨q, rfl⟩
      rw [mapTileLabel_translate, mapTileLabel_protoTile, ← Finset.mem_coe,
        ← mapTileLabel_omegaSub_extend q x] at hs
      rcases hs with ⟨r, hr, rfl⟩
      exact ⟨r, ⟨(protoTile q).translate x, ht, hr⟩, rfl⟩

/-! ### 2. 1D Fibonacci grid words `fibWord1` and cumulative coordinates -/

/-- 1D Fibonacci word substitution `A ↦ [A, B]`, `B ↦ [A]`. -/
def fibSubWord1 : FibLabel1 → List FibLabel1
  | .A => [.A, .B]
  | .B => [.A]

@[simp] theorem fibSubWord1_A : fibSubWord1 .A = [.A, .B] := by rfl
@[simp] theorem fibSubWord1_B : fibSubWord1 .B = [.A] := by rfl

/-- Iterated 1D Fibonacci word `fibWord1 k c` obtained after `k` steps from `c`. -/
def fibWord1 : ℕ → FibLabel1 → List FibLabel1
  | 0, c => [c]
  | k + 1, c => (fibWord1 k c).flatMap fibSubWord1

@[simp] theorem fibWord1_zero (c : FibLabel1) : fibWord1 0 c = [c] := by rfl

theorem fibWord1_succ (k : ℕ) (c : FibLabel1) :
    fibWord1 (k + 1) c = (fibWord1 k c).flatMap fibSubWord1 := by rfl

theorem fibWord1_succ_top (k : ℕ) (c : FibLabel1) :
    fibWord1 (k + 1) c = (fibSubWord1 c).flatMap (fibWord1 k) := by
  induction k generalizing c with
  | zero => cases c <;> rfl
  | succ k ih =>
    calc fibWord1 (k + 2) c
        = (fibWord1 (k + 1) c).flatMap fibSubWord1 := by rfl
      _ = ((fibSubWord1 c).flatMap (fibWord1 k)).flatMap fibSubWord1 := by rw [ih]
      _ = (fibSubWord1 c).flatMap (fun x ↦ (fibWord1 k x).flatMap fibSubWord1) :=
          List.flatMap_assoc
      _ = (fibSubWord1 c).flatMap (fibWord1 (k + 1)) := by rfl

/-- Decomposition of `fibWord1 (k + 1) .A` as `fibWord1 k .A ++ fibWord1 k .B`. -/
theorem fibWord1_succ_A (k : ℕ) :
    fibWord1 (k + 1) .A = fibWord1 k .A ++ fibWord1 k .B := by
  simpa [fibSubWord1] using fibWord1_succ_top k .A

/-- Identity `fibWord1 (k + 1) .B = fibWord1 k .A`. -/
theorem fibWord1_succ_B (k : ℕ) :
    fibWord1 (k + 1) .B = fibWord1 k .A := by
  simpa [fibSubWord1] using fibWord1_succ_top k .B

private lemma fibWord1_lengths (k : ℕ) :
    (fibWord1 k .A).length = Nat.fib (k + 2) ∧ (fibWord1 k .B).length = Nat.fib (k + 1) := by
  induction k with
  | zero => simp [fibWord1]
  | succ k ih =>
    rw [fibWord1_succ_A, fibWord1_succ_B, List.length_append, ih.1, ih.2]
    exact ⟨by rw [add_comm, ← Nat.fib_add_two], rfl⟩

/-- Length of `fibWord1 k .A` equals `Nat.fib (k + 2)`. -/
theorem fibWord1_length_A (k : ℕ) : (fibWord1 k .A).length = Nat.fib (k + 2) :=
  (fibWord1_lengths k).1

/-- Length of `fibWord1 k .B` equals `Nat.fib (k + 1)`. -/
theorem fibWord1_length_B (k : ℕ) : (fibWord1 k .B).length = Nat.fib (k + 1) :=
  (fibWord1_lengths k).2

/-- Exact `GoldenCoord` width of a 1D Fibonacci letter (`φ` for `A`, `1` for `B`). -/
def fibWidth1G : FibLabel1 → GoldenCoord
  | .A => GoldenCoord.phi
  | .B => 1

@[simp] theorem fibWidth1G_A : fibWidth1G .A = GoldenCoord.phi := by rfl
@[simp] theorem fibWidth1G_B : fibWidth1G .B = 1 := by rfl

private lemma fibWidth1G_pos (c : FibLabel1) : 0 < (fibWidth1G c).toReal := by
  cases c
  · simp only [fibWidth1G, GoldenCoord.toReal_phi]; exact Real.goldenRatio_pos
  · simp [fibWidth1G]

/-- Total `GoldenCoord` width of a 1D Fibonacci word. -/
def totalWidthG : List FibLabel1 → GoldenCoord
  | [] => 0
  | c :: cs => fibWidth1G c + totalWidthG cs

@[simp] theorem totalWidthG_nil : totalWidthG [] = 0 := by rfl
@[simp] theorem totalWidthG_cons (c : FibLabel1) (cs : List FibLabel1) :
    totalWidthG (c :: cs) = fibWidth1G c + totalWidthG cs := by rfl

theorem totalWidthG_append (w₁ w₂ : List FibLabel1) :
    totalWidthG (w₁ ++ w₂) = totalWidthG w₁ + totalWidthG w₂ := by
  induction w₁ with
  | nil => simp [totalWidthG, gc_zero_add]
  | cons c cs ih => simp [totalWidthG, ih, gc_add_assoc]

/-- Total width of `fibWord1 k .A` equals `φ ^ (k + 1)`. -/
theorem totalWidthG_fibWord1_A (k : ℕ) :
    totalWidthG (fibWord1 k .A) = GoldenCoord.phiPow (k + 1) := by
  have hpair : ∀ n, totalWidthG (fibWord1 n .A) = GoldenCoord.phiPow (n + 1) ∧
      totalWidthG (fibWord1 n .B) = GoldenCoord.phiPow n := by
    intro n
    induction n with
    | zero =>
      exact ⟨by simp [fibWord1, totalWidthG, fibWidth1G, gc_add_zero, gc_phiPow_one],
        by simp [fibWord1, totalWidthG, fibWidth1G, gc_add_zero, gc_phiPow_zero]⟩
    | succ n ih =>
      rw [fibWord1_succ_A, fibWord1_succ_B, totalWidthG_append, ih.1, ih.2]
      exact ⟨(gc_phiPow_add_two n).symm, rfl⟩
  exact (hpair k).1

/-- Total width of `fibWord1 k .B` equals `φ ^ k`. -/
theorem totalWidthG_fibWord1_B (k : ℕ) :
    totalWidthG (fibWord1 k .B) = GoldenCoord.phiPow k := by
  cases k with
  | zero => simp [fibWord1, totalWidthG, fibWidth1G, gc_add_zero, gc_phiPow_zero]
  | succ k => rw [fibWord1_succ_B, totalWidthG_fibWord1_A]

/-- Cumulative golden-integer grid endpoints of a 1D Fibonacci word, starting at `0`. -/
def fibGridOffsetsG : List FibLabel1 → List GoldenCoord
  | [] => [0]
  | c :: cs => 0 :: (fibGridOffsetsG cs).map (fibWidth1G c + ·)

@[simp] theorem fibGridOffsetsG_nil : fibGridOffsetsG [] = [0] := by rfl
@[simp] theorem fibGridOffsetsG_cons (c : FibLabel1) (cs : List FibLabel1) :
    fibGridOffsetsG (c :: cs) = 0 :: (fibGridOffsetsG cs).map (fibWidth1G c + ·) := by rfl

theorem fibGridOffsetsG_length (w : List FibLabel1) :
    (fibGridOffsetsG w).length = w.length + 1 := by
  induction w with | nil => rfl | cons c cs ih => simp [fibGridOffsetsG, ih]

theorem fibGridOffsetsG_zero (w : List FibLabel1) :
    (fibGridOffsetsG w)[0]'(by rw [fibGridOffsetsG_length]; omega) = 0 := by
  cases w <;> rfl

theorem fibGridOffsetsG_last (w : List FibLabel1) :
    (fibGridOffsetsG w)[w.length]'(by rw [fibGridOffsetsG_length]; omega) = totalWidthG w := by
  induction w with | nil => rfl | cons c cs ih => simp [fibGridOffsetsG, totalWidthG, ih]

theorem fibGridOffsetsG_succ (w : List FibLabel1) (i : ℕ) (hi : i < w.length) :
    (fibGridOffsetsG w)[i + 1]'(by rw [fibGridOffsetsG_length]; omega) =
      (fibGridOffsetsG w)[i]'(by rw [fibGridOffsetsG_length]; omega) + fibWidth1G w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero =>
      simp only [fibGridOffsetsG, List.getElem_cons_succ, List.getElem_map,
        fibGridOffsetsG_zero, List.getElem_cons_zero, gc_add_zero, gc_zero_add]
    | succ i =>
      simp only [fibGridOffsetsG, List.getElem_cons_succ, List.getElem_map]
      rw [ih i (by simpa using hi), gc_add_assoc]

/-- Strict monotonicity of cumulative real grid coordinates along `fibGridOffsetsG w`. -/
theorem fibGridOffsetsG_strictMono (w : List FibLabel1) {i j : ℕ}
    (hj : j < (fibGridOffsetsG w).length) (hij : i < j) :
    (fibGridOffsetsG w)[i].toReal < (fibGridOffsetsG w)[j].toReal := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero =>
    rw [fibGridOffsetsG_succ w i (by rw [fibGridOffsetsG_length] at hj; omega)]
    simpa [GoldenCoord.toReal_add] using fibWidth1G_pos _
  | succ d ih =>
    have hlt := ih (by omega) (by omega)
    have hj' : (i + d + 1) + 1 < (fibGridOffsetsG w).length := by omega
    have hsucc := fibGridOffsetsG_succ w (i + d + 1)
      (by rw [fibGridOffsetsG_length] at hj'; omega)
    have heq : (fibGridOffsetsG w)[i + d + 1 + 1]'hj =
        (fibGridOffsetsG w)[(i + d + 1) + 1]'hj' := rfl
    have hstep : ((fibGridOffsetsG w)[i + d + 1]'(by omega)).toReal <
        ((fibGridOffsetsG w)[i + d + 1 + 1]'hj).toReal := by
      rw [heq, hsucc]
      simpa [GoldenCoord.toReal_add] using fibWidth1G_pos _
    exact lt_trans hlt (by simpa [add_assoc] using hstep)

/-- Cumulative golden-integer grid coordinates for the `k`-th Fibonacci word `fibWord1 k c`. -/
def fibGridOffsets1 (k : ℕ) (c : FibLabel1) : List GoldenCoord :=
  fibGridOffsetsG (fibWord1 k c)

theorem fibGridOffsets1_def (k : ℕ) (c : FibLabel1) :
    fibGridOffsets1 k c = fibGridOffsetsG (fibWord1 k c) := by rfl

theorem fibGridOffsets1_length_A (k : ℕ) :
    (fibGridOffsets1 k .A).length = Nat.fib (k + 2) + 1 := by
  rw [fibGridOffsets1, fibGridOffsetsG_length, fibWord1_length_A]

theorem fibGridOffsets1_length_B (k : ℕ) :
    (fibGridOffsets1 k .B).length = Nat.fib (k + 1) + 1 := by
  rw [fibGridOffsets1, fibGridOffsetsG_length, fibWord1_length_B]

theorem fibGridOffsets1_last_A (k : ℕ) :
    (fibGridOffsets1 k .A)[Nat.fib (k + 2)]'(by rw [fibGridOffsets1_length_A]; omega) =
      GoldenCoord.phiPow (k + 1) := by
  have heq : (fibGridOffsets1 k .A)[Nat.fib (k + 2)]'(by rw [fibGridOffsets1_length_A]; omega) =
      (fibGridOffsetsG (fibWord1 k .A))[(fibWord1 k .A).length]'(by
        rw [fibGridOffsetsG_length]; omega) := by
    congr 1; exact (fibWord1_length_A k).symm
  rw [heq, fibGridOffsetsG_last, totalWidthG_fibWord1_A]

/-! ### 3. Ordered `k`-supertiles, supertile decorations, and total order -/

/-- Ordered list of decorated tiles `(label, ox, oy)` in the `k`-supertile `ω^k(p)`. -/
def omegaList : ℕ → Proto24 → List (Proto24 × GoldenCoord × GoldenCoord)
  | 0, p => [(p, 0, 0)]
  | k + 1, p => (omegaChildren p).flatMap fun c ↦
      (omegaList k c.1).map fun y ↦
        (y.1, c.2.1.mulPhiPow k + y.2.1, c.2.2.mulPhiPow k + y.2.2)

@[simp] theorem omegaList_zero (p : Proto24) : omegaList 0 p = [(p, 0, 0)] := by rfl

theorem omegaList_succ (k : ℕ) (p : Proto24) :
    omegaList (k + 1) p = (omegaChildren p).flatMap fun c ↦
      (omegaList k c.1).map fun y ↦
        (y.1, c.2.1.mulPhiPow k + y.2.1, c.2.2.mulPhiPow k + y.2.2) := by rfl

/-- Single-step bottom-up expansion of an ordered tile list under `ω`. -/
def omegaStepList (L : List (Proto24 × GoldenCoord × GoldenCoord)) :
    List (Proto24 × GoldenCoord × GoldenCoord) :=
  L.flatMap fun y ↦ (omegaChildren y.1).map fun c ↦
    (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)

theorem omegaStepList_def (L : List (Proto24 × GoldenCoord × GoldenCoord)) :
    omegaStepList L = L.flatMap fun y ↦ (omegaChildren y.1).map fun c ↦
      (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2) := by rfl

/-- Bottom-up expansion equality `ω^{k+1}(p) = ω(ω^k(p))` on ordered tile lists. -/
theorem omegaList_succ_eq_step (k : ℕ) (p : Proto24) :
    omegaList (k + 1) p = omegaStepList (omegaList k p) := by
  induction k generalizing p with
  | zero =>
    simp only [omegaList, omegaStepList, GoldenCoord.mulPhiPow_zero, List.map_cons,
      List.map_nil, gc_add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      gc_mulPhi_zero, gc_zero_add]
    induction (omegaChildren p) with
    | nil => rfl
    | cons a as ih => simp [ih]
  | succ k ih =>
    calc omegaList (k + 2) p
        = (omegaChildren p).flatMap fun c ↦ (omegaStepList (omegaList k c.1)).map fun y ↦
            (y.1, c.2.1.mulPhiPow (k + 1) + y.2.1, c.2.2.mulPhiPow (k + 1) + y.2.2) := by
          change (omegaChildren p).flatMap (fun c ↦ (omegaList (k + 1) c.1).map _) = _
          congr 1; funext c; rw [ih c.1]
      _ = (omegaChildren p).flatMap fun c ↦ (omegaList k c.1).flatMap fun z ↦
            (omegaChildren z.1).map fun d ↦
              (d.1, c.2.1.mulPhiPow (k + 1) + (z.2.1.mulPhi + d.2.1),
                c.2.2.mulPhiPow (k + 1) + (z.2.2.mulPhi + d.2.2)) := by
          congr 1; funext c
          simp only [omegaStepList, List.map_flatMap, List.map_map, Function.comp_def]
      _ = omegaStepList (omegaList (k + 1) p) := by
          simp only [omegaStepList, omegaList, List.flatMap_assoc, List.flatMap_map,
            gc_mulPhi_add, GoldenCoord.mulPhiPow_succ, gc_add_assoc]

theorem omegaList_nonempty (k : ℕ) (p : Proto24) : omegaList k p ≠ [] := by
  induction k generalizing p with
  | zero => simp [omegaList]
  | succ k ih =>
    simp only [omegaList, ne_eq, List.flatMap_eq_nil_iff, not_forall]
    let h := (omegaChildren p).head (omegaChildren_nonempty p)
    exact ⟨h, List.head_mem _, fun hm ↦ ih h.1 (List.map_eq_nil_iff.mp hm)⟩

/-- Convert an entry `(q, ox, oy)` in `omegaList` to its translated `EuclideanTile`. -/
noncomputable def tileOfEntry (x : Proto24 × GoldenCoord × GoldenCoord) : EuclideanTile 2 Proto24 :=
  (protoTile x.1).translate (pt2 x.2.1.toReal x.2.2.toReal)

theorem tileOfEntry_def (x : Proto24 × GoldenCoord × GoldenCoord) :
    tileOfEntry x = (protoTile x.1).translate (pt2 x.2.1.toReal x.2.2.toReal) := by rfl

private lemma tileOfEntry_extend_step (ox oy : GoldenCoord)
    (c : Proto24) (ox' oy' : GoldenCoord) :
    ((protoTile c).translate (pt2 ox'.toReal oy'.toReal)).translate
        (omegaSub.factor • pt2 ox.toReal oy.toReal) =
      tileOfEntry (c, ox.mulPhi + ox', oy.mulPhi + oy') := by
  rw [EuclideanTile.translate_translate, tileOfEntry, omegaSub_factor]
  simp only [GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhi, pt2_smul, pt2_add]
  congr 1; ext i; fin_cases i <;> simp [add_comm, mul_comm]

/-- Exact tile-membership match between `omegaList k p` and
`omegaSub.supertilePatch k (protoTile p)`. -/
theorem mem_omegaList_tiles_iff (k : ℕ) (p : Proto24) (t : EuclideanTile 2 Proto24) :
    t ∈ (omegaList k p).map tileOfEntry ↔
      t ∈ (omegaSub.supertilePatch k (protoTile p)).tiles := by
  have hpω : protoTile p ∈ omegaSub.protoset := (mem_omegaSub_protoset_iff _).mpr ⟨p, rfl⟩
  induction k generalizing t with
  | zero =>
    have h0 : (omegaList 0 p).map tileOfEntry = [protoTile p] := by
      simp [omegaList, tileOfEntry]
    rw [h0, TileSubstitution.supertilePatch_zero, TilePatch.tiles_singleton]
    simp
  | succ k ih =>
    rw [omegaList_succ_eq_step, omegaSub.mem_tiles_supertilePatch_succ hpω]
    simp only [List.mem_map, omegaStepList, List.mem_flatMap]
    constructor
    · rintro ⟨x, ⟨⟨q, ox, oy⟩, hy, ⟨c, ox', oy'⟩, hc, rfl⟩, rfl⟩
      refine ⟨tileOfEntry (q, ox, oy), (ih _).mp (List.mem_map.mpr ⟨_, hy, rfl⟩), ?_⟩
      have hqω : protoTile q ∈ omegaSub.protoset := (mem_omegaSub_protoset_iff _).mpr ⟨q, rfl⟩
      rw [tileOfEntry, omegaSub.extend_translate hqω _, TilePatch.mem_translate_tiles_iff]
      exact ⟨_, (mem_omegaPatch_tiles_iff q _).mpr ⟨(c, ox', oy'), hc, rfl⟩,
        tileOfEntry_extend_step ox oy c ox' oy'⟩
    · rintro ⟨s, hs, ht⟩
      rcases List.mem_map.mp ((ih s).mpr hs) with ⟨⟨q, ox, oy⟩, hy, rfl⟩
      have hqω : protoTile q ∈ omegaSub.protoset := (mem_omegaSub_protoset_iff _).mpr ⟨q, rfl⟩
      rw [tileOfEntry, omegaSub.extend_translate hqω _, TilePatch.mem_translate_tiles_iff] at ht
      rcases ht with ⟨u, hu, rfl⟩
      rcases (mem_omegaPatch_tiles_iff q _).mp hu with ⟨⟨c, ox', oy'⟩, hc, rfl⟩
      exact ⟨_, ⟨⟨q, ox, oy⟩, hy, (c, ox', oy'), hc, rfl⟩,
        (tileOfEntry_extend_step ox oy c ox' oy').symm⟩

/-- Exact tile-set match between `omegaList k p` and `omegaSub.supertilePatch k (protoTile p)`. -/
theorem omegaList_toFinset_tiles (k : ℕ) (p : Proto24) :
    (by classical exact ((omegaList k p).map tileOfEntry).toFinset) =
      (omegaSub.supertilePatch k (protoTile p)).tiles := by
  classical
  ext t
  rw [List.mem_toFinset, mem_omegaList_tiles_iff]

private def entryStartG (x : Proto24 × GoldenCoord × GoldenCoord) : GoldenCoord × GoldenCoord :=
  (x.2.1 + (protoStartG x.1).1, x.2.2 + (protoStartG x.1).2)

private def entryEndG (x : Proto24 × GoldenCoord × GoldenCoord) : GoldenCoord × GoldenCoord :=
  (x.2.1 + (protoEndG x.1).1, x.2.2 + (protoEndG x.1).2)

/-- The first tile's shifted decoration start point matches `φ^k • protoStartG p`. -/
theorem omegaList_head_start (k : ℕ) (p : Proto24) :
    let h := (omegaList k p).head (omegaList_nonempty k p)
    (h.2.1 + (protoStartG h.1).1, h.2.2 + (protoStartG h.1).2) =
      ((protoStartG p).1.mulPhiPow k, (protoStartG p).2.mulPhiPow k) := by
  induction k generalizing p with
  | zero => simp [omegaList, gc_zero_add]
  | succ k ih =>
    have hhead := head_flatMap (omegaChildren p)
      (fun c ↦ (omegaList k c.1).map fun y ↦
        (y.1, c.2.1.mulPhiPow k + y.2.1, c.2.2.mulPhiPow k + y.2.2))
      (omegaChildren_nonempty p)
      (fun c _ hm ↦ omegaList_nonempty k c.1 (List.map_eq_nil_iff.mp hm))
      (omegaList_nonempty (k + 1) p)
    set c₀ := (omegaChildren p).head (omegaChildren_nonempty p)
    have hsub : (omegaList (k + 1) p).head (omegaList_nonempty (k + 1) p) =
        let y := (omegaList k c₀.1).head (omegaList_nonempty k c₀.1)
        (y.1, c₀.2.1.mulPhiPow k + y.2.1, c₀.2.2.mulPhiPow k + y.2.2) := by
      simpa [omegaList, List.head_map] using hhead
    rw [hsub]; dsimp only
    have ihc := ih c₀.1; have hc := omegaChildren_head_start p
    have ih1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) ihc
    have ih2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) ihc
    have hc1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) hc
    have hc2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) hc
    simp only [Function.comp_apply, GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow,
      GoldenCoord.toReal_mulPhi] at ih1 ih2 hc1 hc2
    refine Prod.ext (GoldenCoord.toReal_injective ?_) (GoldenCoord.toReal_injective ?_) <;>
      simp only [GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow]
    · rw [add_assoc, ih1, ← add_mul, hc1, pow_succ']; ring
    · rw [add_assoc, ih2, ← add_mul, hc2, pow_succ']; ring

/-- The last tile's shifted decoration end point matches `φ^k • protoEndG p`. -/
theorem omegaList_last_end (k : ℕ) (p : Proto24) :
    let l := (omegaList k p).getLast (omegaList_nonempty k p)
    (l.2.1 + (protoEndG l.1).1, l.2.2 + (protoEndG l.1).2) =
      ((protoEndG p).1.mulPhiPow k, (protoEndG p).2.mulPhiPow k) := by
  induction k generalizing p with
  | zero => simp [omegaList, gc_zero_add]
  | succ k ih =>
    have hlast := getLast_flatMap (omegaChildren p)
      (fun c ↦ (omegaList k c.1).map fun y ↦
        (y.1, c.2.1.mulPhiPow k + y.2.1, c.2.2.mulPhiPow k + y.2.2))
      (omegaChildren_nonempty p)
      (fun c _ hm ↦ omegaList_nonempty k c.1 (List.map_eq_nil_iff.mp hm))
      (omegaList_nonempty (k + 1) p)
    set c₁ := (omegaChildren p).getLast (omegaChildren_nonempty p)
    have hsub : (omegaList (k + 1) p).getLast (omegaList_nonempty (k + 1) p) =
        let y := (omegaList k c₁.1).getLast (omegaList_nonempty k c₁.1)
        (y.1, c₁.2.1.mulPhiPow k + y.2.1, c₁.2.2.mulPhiPow k + y.2.2) := by
      simpa [omegaList, List.getLast_map] using hlast
    rw [hsub]; dsimp only
    have ihc := ih c₁.1; have hc := omegaChildren_last_end p
    have ih1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) ihc
    have ih2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) ihc
    have hc1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) hc
    have hc2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) hc
    simp only [Function.comp_apply, GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow,
      GoldenCoord.toReal_mulPhi] at ih1 ih2 hc1 hc2
    refine Prod.ext (GoldenCoord.toReal_injective ?_) (GoldenCoord.toReal_injective ?_) <;>
      simp only [GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow]
    · rw [add_assoc, ih1, ← add_mul, hc1, pow_succ']; ring
    · rw [add_assoc, ih2, ← add_mul, hc2, pow_succ']; ring

/-- Consecutive tiles in `omegaList k p` share their shifted decoration endpoint/startpoint. -/
theorem omegaList_adj_chain (k : ℕ) (p : Proto24) (i : ℕ) (hi : i + 1 < (omegaList k p).length) :
    let a := (omegaList k p)[i]
    let b := (omegaList k p)[i + 1]
    (a.2.1 + (protoEndG a.1).1, a.2.2 + (protoEndG a.1).2) =
      (b.2.1 + (protoStartG b.1).1, b.2.2 + (protoStartG b.1).2) := by
  induction k generalizing p i with
  | zero => simp [omegaList] at hi
  | succ k ih =>
    let F : Proto24 × GoldenCoord × GoldenCoord → List (Proto24 × GoldenCoord × GoldenCoord) :=
      fun c ↦ (omegaList k c.1).map fun y ↦
        (y.1, c.2.1.mulPhiPow k + y.2.1, c.2.2.mulPhiPow k + y.2.2)
    have hne : ∀ c ∈ omegaChildren p, F c ≠ [] :=
      fun c _ hm ↦ omegaList_nonempty k c.1 (List.map_eq_nil_iff.mp hm)
    refine flatMap_adj_prop (fun a b ↦ entryEndG a = entryStartG b) (omegaChildren p) F hne
      (fun c _ j hj ↦ ?_) (fun j hj ↦ ?_) i hi
    · simp only [F, List.length_map] at hj
      simp only [F, List.getElem_map, entryEndG, entryStartG]
      have hsub := ih c.1 j hj
      have hs1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) hsub
      have hs2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) hsub
      simp only [Function.comp_apply, GoldenCoord.toReal_add] at hs1 hs2
      refine Prod.ext (GoldenCoord.toReal_injective ?_) (GoldenCoord.toReal_injective ?_) <;>
        simp only [GoldenCoord.toReal_add] <;> linarith
    · simp only [F, List.getLast_map, List.head_map, entryEndG, entryStartG]
      have hl := omegaList_last_end k (omegaChildren p)[j].1
      have hh := omegaList_head_start k (omegaChildren p)[j + 1].1
      have hadj := omegaChildren_adj_chain p j hj
      have hl1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) hl
      have hl2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) hl
      have hh1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) hh
      have hh2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) hh
      have ha1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) hadj
      have ha2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) hadj
      simp only [Function.comp_apply, GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow]
        at hl1 hl2 hh1 hh2 ha1 ha2
      refine Prod.ext (GoldenCoord.toReal_injective ?_) (GoldenCoord.toReal_injective ?_) <;>
        simp only [GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow]
      · rw [add_assoc, hl1, add_assoc, hh1, ← add_mul, ← add_mul, ha1]
      · rw [add_assoc, hl2, add_assoc, hh2, ← add_mul, ← add_mul, ha2]

private noncomputable def castPath {x y x' y' : EuclideanSpace ℝ (Fin 2)}
    (hx : x = x') (hy : y = y') (p : Path x y) : Path x' y' := hx ▸ hy ▸ p

private lemma castPath_range {x y x' y' : EuclideanSpace ℝ (Fin 2)}
    (hx : x = x') (hy : y = y') (p : Path x y) :
    Set.range (castPath hx hy p) = Set.range p := by subst hx; subst hy; rfl

private noncomputable def entryPath (x : Proto24 × GoldenCoord × GoldenCoord) :
    Path (pt2 (entryStartG x).1.toReal (entryStartG x).2.toReal)
      (pt2 (entryEndG x).1.toReal (entryEndG x).2.toReal) :=
  castPath
    (by simp [entryStartG, protoDecoration_startPt_eq, pt2_add, add_comm])
    (by simp [entryEndG, protoDecoration_endPt_eq, pt2_add, add_comm])
    ((protoDecoration x.1).toPath.map
      (Homeomorph.addRight (pt2 x.2.1.toReal x.2.2.toReal)).continuous)

private lemma entryPath_range_subset (x : Proto24 × GoldenCoord × GoldenCoord) :
    Set.range (entryPath x) ⊆ (tileOfEntry x).support := by
  rw [entryPath, castPath_range, tileOfEntry, EuclideanTile.support_translate]
  rintro _ ⟨t, rfl⟩
  exact ⟨(protoDecoration x.1).toPath t, (protoDecoration x.1).range_subset ⟨t, rfl⟩, rfl⟩

private noncomputable def concatEntryPaths :
    ∀ (x : Proto24 × GoldenCoord × GoldenCoord) (xs : List (Proto24 × GoldenCoord × GoldenCoord)),
      (∀ i (hi : i + 1 < (x :: xs).length), entryEndG (x :: xs)[i] = entryStartG (x :: xs)[i + 1]) →
      Path (pt2 (entryStartG x).1.toReal (entryStartG x).2.toReal)
        (pt2 (entryEndG ((x :: xs).getLast (by simp))).1.toReal
          (entryEndG ((x :: xs).getLast (by simp))).2.toReal)
  | x, [], _ => entryPath x
  | x, y :: ys, hchain =>
    (entryPath x).trans (castPath
      (congrArg (fun p ↦ pt2 p.1.toReal p.2.toReal) (hchain 0 (by simp)).symm) rfl
      (concatEntryPaths y ys (fun i hi ↦ hchain (i + 1) (by simpa using hi))))

private lemma concatEntryPaths_range_subset (x : Proto24 × GoldenCoord × GoldenCoord)
    (xs : List (Proto24 × GoldenCoord × GoldenCoord))
    (hchain : ∀ i (hi : i + 1 < (x :: xs).length),
      entryEndG (x :: xs)[i] = entryStartG (x :: xs)[i + 1]) :
    Set.range (concatEntryPaths x xs hchain) ⊆ ⋃ u ∈ x :: xs, (tileOfEntry u).support := by
  induction xs generalizing x with
  | nil =>
    intro z hz
    rw [concatEntryPaths] at hz
    exact Set.mem_iUnion₂.mpr ⟨x, by simp, entryPath_range_subset x hz⟩
  | cons y ys ih =>
    rintro _ ⟨t, rfl⟩
    have hsplit : ((entryPath x).trans (castPath
        (congrArg (fun p ↦ pt2 p.1.toReal p.2.toReal) (hchain 0 (by simp)).symm) rfl
        (concatEntryPaths y ys (fun i hi ↦ hchain (i + 1) (by simpa using hi))))) t ∈
        Set.range (entryPath x) ∪ Set.range (concatEntryPaths y ys
          (fun i hi ↦ hchain (i + 1) (by simpa using hi))) := by
      rw [Path.trans_apply]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · right
        rw [← castPath_range (congrArg (fun p ↦ pt2 p.1.toReal p.2.toReal)
          (hchain 0 (by simp)).symm) rfl]
        exact ⟨_, rfl⟩
    rw [concatEntryPaths]
    rcases hsplit with hL | hR
    · exact Set.mem_iUnion₂.mpr ⟨x, by simp, entryPath_range_subset x hL⟩
    · rcases Set.mem_iUnion₂.mp (ih y _ hR) with ⟨u, hu, hzu⟩
      exact Set.mem_iUnion₂.mpr ⟨u, by simp [hu], hzu⟩

/-- Concatenated continuous decoration path of the `k`-supertile `ω^k(p)`. -/
noncomputable def supertileDecoration (k : ℕ) (p : Proto24) :
    Path (Real.goldenRatio ^ k • (protoDecoration p).startPt)
      (Real.goldenRatio ^ k • (protoDecoration p).endPt) :=
  let h := (omegaList k p).head (omegaList_nonempty k p)
  let hcons : omegaList k p = h :: (omegaList k p).tail :=
    (List.cons_head_tail (omegaList_nonempty k p)).symm
  castPath
    (by rw [protoDecoration_startPt_eq, pt2_smul]; have hs := omegaList_head_start k p
        dsimp only at hs; simp [entryStartG, h, hs, mul_comm])
    (by rw [protoDecoration_endPt_eq, pt2_smul]; have hl := omegaList_last_end k p
        dsimp only at hl
        have hlast : (h :: (omegaList k p).tail).getLast (by simp) =
            (omegaList k p).getLast (omegaList_nonempty k p) := by simp only [← hcons]
        rw [hlast]; simp [entryEndG, hl, mul_comm])
    (concatEntryPaths h (omegaList k p).tail (fun i hi ↦ by
      have hi' : i + 1 < (omegaList k p).length := by rw [hcons]; exact hi
      have hadj := omegaList_adj_chain k p i hi'
      dsimp only at hadj
      simpa only [← hcons, entryEndG, entryStartG] using hadj))

/-- Proposition (`main.tex:2694-2696`): `supertileDecoration k p` lies inside the support of
`ω^k(p)` and connects `φ^k • startPt` to `φ^k • endPt`. -/
theorem proposition_supertile_decoration (k : ℕ) (p : Proto24) :
    Set.range (supertileDecoration k p) ⊆
      (omegaSub.supertilePatch k (protoTile p)).support := by
  intro z hz
  rw [supertileDecoration, castPath_range] at hz
  rcases Set.mem_iUnion₂.mp (concatEntryPaths_range_subset _ _ _ hz) with ⟨x, hx, hzx⟩
  have hx' : x ∈ omegaList k p := by rwa [← List.cons_head_tail (omegaList_nonempty k p)]
  exact TilePatch.mem_support_iff.mpr
    ⟨tileOfEntry x, (mem_omegaList_tiles_iff k p _).mp (List.mem_map.mpr ⟨x, hx', rfl⟩), hzx⟩

/-- Index of a tile of `ω^k(p)` along the decoration traversal `omegaList k p`. -/
noncomputable def supertileIdx (k : ℕ) (p : Proto24)
    (t : ↥(omegaSub.supertilePatch k (protoTile p)).tiles) : ℕ := by
  classical
  exact ((omegaList k p).map tileOfEntry).idxOf t.1

theorem supertileIdx_lt_length (k : ℕ) (p : Proto24)
    (t : ↥(omegaSub.supertilePatch k (protoTile p)).tiles) :
    supertileIdx k p t < ((omegaList k p).map tileOfEntry).length := by
  classical
  have ht : t.1 ∈ (omegaList k p).map tileOfEntry := (mem_omegaList_tiles_iff k p t.1).mpr t.2
  simpa only [supertileIdx] using List.idxOf_lt_length_iff.mpr ht

theorem getElem_supertileIdx (k : ℕ) (p : Proto24)
    (t : ↥(omegaSub.supertilePatch k (protoTile p)).tiles) :
    ((omegaList k p).map tileOfEntry)[supertileIdx k p t]'(supertileIdx_lt_length k p t) = t.1 := by
  classical
  simp [supertileIdx]

theorem supertileIdx_injective (k : ℕ) (p : Proto24) :
    Function.Injective (supertileIdx k p) := by
  intro a b hab
  apply Subtype.ext
  calc a.1 = ((omegaList k p).map tileOfEntry)[supertileIdx k p a]'(supertileIdx_lt_length k p a) :=
      (getElem_supertileIdx k p a).symm
    _ = ((omegaList k p).map tileOfEntry)[supertileIdx k p b]'(supertileIdx_lt_length k p b) := by
      simp [hab]
    _ = b.1 := getElem_supertileIdx k p b

theorem supertileIdx_getElem (k : ℕ) (p : Proto24)
    (hnodup : ((omegaList k p).map tileOfEntry).Nodup) {i : ℕ}
    (hi : i < ((omegaList k p).map tileOfEntry).length)
    (t : ↥(omegaSub.supertilePatch k (protoTile p)).tiles)
    (ht : ((omegaList k p).map tileOfEntry)[i]'hi = t.1) :
    supertileIdx k p t = i :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨supertileIdx k p t, supertileIdx_lt_length k p t⟩) (a₂ := ⟨i, hi⟩)
    (by simp only [getElem_supertileIdx, ht]))

/-- Total order `≲` on the tiles of `ω^k(p)` induced by the supertile decoration
(`main.tex:2709`). -/
@[instance_reducible]
noncomputable def supertileOrder (k : ℕ) (p : Proto24) :
    LinearOrder ↥(omegaSub.supertilePatch k (protoTile p)).tiles :=
  LinearOrder.lift' (supertileIdx k p) (supertileIdx_injective k p)

theorem supertileOrder_le_iff (k : ℕ) (p : Proto24)
    (t₁ t₂ : ↥(omegaSub.supertilePatch k (protoTile p)).tiles) :
    (supertileOrder k p).le t₁ t₂ ↔ supertileIdx k p t₁ ≤ supertileIdx k p t₂ := by
  rfl

theorem supertileOrder_lt_iff (k : ℕ) (p : Proto24)
    (t₁ t₂ : ↥(omegaSub.supertilePatch k (protoTile p)).tiles) :
    (supertileOrder k p).lt t₁ t₂ ↔ supertileIdx k p t₁ < supertileIdx k p t₂ := by
  have h : (supertileOrder k p).lt t₁ t₂ ↔
      (supertileOrder k p).le t₁ t₂ ∧ ¬ (supertileOrder k p).le t₂ t₁ :=
    @lt_iff_le_not_ge _ (supertileOrder k p).toPreorder t₁ t₂
  rw [h, supertileOrder_le_iff, supertileOrder_le_iff]
  omega

end Papers.arxiv_2406_05583
