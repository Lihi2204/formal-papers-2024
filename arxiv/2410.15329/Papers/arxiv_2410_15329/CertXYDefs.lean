module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertXYPart30
public import Papers.arxiv_2410_15329.CertXYPolyNeg

/-!
# Certificate Tree Definitions and Chunked Evaluator for `CertSwapXY`

Supporting branch-and-bound subtrees and chunked equivalence lemmas for `certDiff4XY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1189 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨3, (-3), 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1190 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩), (1, .pos ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1191 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, 3, (-3)⟩), (3, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1192 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-3), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1193 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 2, (-2)⟩), (2, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1194 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 2, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1195 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-3), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1196 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1197 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1198 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 4, (-4)⟩), (3, .pos ⟨1, 0, 0⟩), (4, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1199 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1200 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1201 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-4), 2⟩), (3, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1202 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩),
    (3, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1203 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨2, (-3), 1⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1204 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨4, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1205 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1206 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1207 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1208 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨4, (-3), 0⟩), (3, .pos ⟨(-3), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1209 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1210 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-2), 2, (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1211 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩),
    (1, .pos ⟨4, (-1), (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1212 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 2⟩), (2, .pos ⟨2, (-1), 0⟩), (2, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1213 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨8, 0, (-4)⟩), (4, .pos ⟨(-1), 1, 0⟩), (4, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1214 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨2, 1, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1215 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 1, (-3)⟩), (2, .pos ⟨(-1), 1, 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1216 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-2), 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1217 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1218 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1219 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1220 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1221 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1222 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 0, (-3)⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1223 : List (ℕ × LinAtom) :=
  [(4, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1224 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨3, (-3), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1225 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-3), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1226 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1227 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, (-5), 3⟩), (3, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1228 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨1, (-4), 2⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1229 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩),
    (3, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1230 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨2, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1231 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨6, (-6), 1⟩), (5, .nonneg ⟨(-2), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1232 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1233 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1234 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-9), (-1), 3⟩), (2, .pos ⟨3, (-1), 0⟩), (3, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1235 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-6), (-1), 2⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (2, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1236 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1237 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1238 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-6), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1239 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨4, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1240 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨10, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩),
    (3, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1241 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, (-3), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1242 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 1, (-1)⟩), (1, .pos ⟨5, (-3), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1243 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨(-5), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1244 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, 0, (-3)⟩), (3, .nonneg ⟨(-1), (-1), 1⟩),
    (3, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1245 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1246 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-3), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1247 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-3), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1248 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1249 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1250 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1251 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-4), 2⟩), (3, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1252 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩), (3, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1253 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨2, (-3), 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n93_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk1210, xy_fk42
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk49
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk60, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk771, xy_fk28, xy_fk1211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk50,
            xy_fk33, xy_fk28, xy_fk1212, xy_fk60, xy_fk28, xy_fk1213
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk50,
            xy_fk33, xy_fk28, xy_fk50, xy_fk40, xy_fk1214, xy_fk388
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk50,
            xy_fk33, xy_fk28, xy_fk50, xy_fk40, xy_fk1214, xy_fk1215
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk49
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk1191
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1193
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1193
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk60], xy_eN (-1), xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk860], xy_eP 0 [xy_fk861], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk791], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk55], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk1216], xy_eP 0 [xy_fk1216],
        xy_eP 0 [xy_fk49], xy_eP 0 [xy_fk49], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk1007],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1217],
        xy_eP 0 [xy_fk1217], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eN (-1), xy_eP 0 [xy_fk1009],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1218],
        xy_eP 0 [xy_fk1218], xy_eP 0 [xy_fk1219], xy_eP 0 [xy_fk1219],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk798], xy_eN (-1),
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk790],
        xy_eN (-1), xy_eP 0 [xy_fk49], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk1220],
        xy_eP 0 [xy_fk1220], xy_eP 0 [xy_fk1220], xy_eP 0 [xy_fk1220],
        xy_eP 0 [xy_fk1220], xy_eP 0 [xy_fk1220], xy_eP 0 [xy_fk1220],
        xy_eP 0 [xy_fk1220], xy_eP 0 [xy_fk1220], xy_eP 0 [xy_fk1220],
        xy_eP 0 [xy_fk1220], xy_eP 0 [xy_fk1220], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk49], xy_eP 0 [xy_fk817], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1221], xy_eP 0 [xy_fk1221],
        xy_eP 0 [xy_fk1222], xy_eP 0 [xy_fk1222]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n93_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk46, xy_fk34, xy_fk706
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk60, xy_fk707
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk60, xy_fk1223
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk1210, xy_fk709
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk1210, xy_fk42
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk49
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk1191
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1224
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1193
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1224
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk777, xy_fk1194, xy_fk1225
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1226, xy_fk291, xy_fk1227
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1226, xy_fk291, xy_fk1198
          ],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk44], xy_eP 0 [xy_fk772], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk60], xy_eP 0 [xy_fk1228], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk1229], xy_eP 0 [xy_fk1229],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1230], xy_eP 0 [xy_fk791],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk55], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk717], xy_eP 0 [xy_fk717], xy_eP 0 [xy_fk718],
        xy_eP 0 [xy_fk1231], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1216], xy_eP 0 [xy_fk1216], xy_eP 0 [xy_fk49],
        xy_eP 0 [xy_fk49], xy_eP 0 [xy_fk43], xy_eP 0 [xy_fk43],
        xy_eP 0 [xy_fk1224], xy_eP 0 [xy_fk1224], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eN (-1),
        xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1218], xy_eP 0 [xy_fk1218], xy_eP 0 [xy_fk1219],
        xy_eP 0 [xy_fk1219], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk1232],
        xy_eP 0 [xy_fk1232], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk723],
        xy_eP 0 [xy_fk1081], xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk1082],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk1233],
        xy_eP 0 [xy_fk1233], xy_eN (-1), xy_eP 0 [xy_fk1234], xy_eN (-1),
        xy_eP 0 [xy_fk1235], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk39],
        xy_eP 0 [xy_fk39], xy_eP 0 [xy_fk39], xy_eP 0 [xy_fk39],
        xy_eP 0 [xy_fk39], xy_eP 0 [xy_fk39], xy_eP 0 [xy_fk39],
        xy_eP 0 [xy_fk39], xy_eP 0 [xy_fk39], xy_eP 0 [xy_fk39]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n93 : BndCert :=
  (.branch (.pos ⟨2, (-1), 0⟩)
  xy_n93_leaf1
  xy_n93_leaf2)

/-- Defining equation for `xy_n93`. -/
lemma xy_n93_def : xy_n93 =
  (.branch (.pos ⟨2, (-1), 0⟩)
  xy_n93_leaf1
  xy_n93_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n94_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1236, xy_fk241, xy_fk9, xy_fk1236, xy_fk327
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1236, xy_fk241, xy_fk9, xy_fk1236, xy_fk1237
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1236, xy_fk1238, xy_fk0, xy_fk1239, xy_fk1237
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1236, xy_fk1238, xy_fk0, xy_fk1239, xy_fk1240
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1241, xy_fk93, xy_fk1242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1241, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk254, xy_fk1090, xy_fk37, xy_fk1237
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk1243, xy_fk372, xy_fk28, xy_fk1237
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk1243, xy_fk372, xy_fk28, xy_fk1244
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk257, xy_fk40, xy_fk1094, xy_fk1138
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk257, xy_fk40, xy_fk1094, xy_fk1237
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk1245, xy_fk33, xy_fk1095, xy_fk1237
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk49
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk1191
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1246
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1193
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1246
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk777, xy_fk1194, xy_fk1247
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1248, xy_fk291, xy_fk1249
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1248, xy_fk291, xy_fk1198
          ],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk1105], xy_eP 0 [xy_fk772], xy_eN (-1),
        xy_eP 0 [xy_fk1241], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk1241], xy_eP 0 [xy_fk1250], xy_eP 0 [xy_fk60],
        xy_eP 0 [xy_fk1251], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk1252], xy_eP 0 [xy_fk1252], xy_eP 0 [xy_fk1241],
        xy_eP 0 [xy_fk1250], xy_eP 0 [xy_fk1253], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk1250], xy_eN (-1), xy_eP 0 [xy_fk55],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk1115], xy_eP 0 [xy_fk1115],
        xy_eP 0 [xy_fk1246], xy_eP 0 [xy_fk1246], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk340], xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1218], xy_eP 0 [xy_fk1218],
        xy_eP 0 [xy_fk1219], xy_eP 0 [xy_fk1219], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk271],
        xy_eP 0 [xy_fk1232], xy_eP 0 [xy_fk1232], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1145], xy_eP 0 [xy_fk1081], xy_eP 0 [xy_fk1082],
        xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk274],
        xy_eP 0 [xy_fk1233], xy_eP 0 [xy_fk1233], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk1235], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n94 : BndCert :=
  (.branch (.pos ⟨3, (-1), 0⟩)
  xy_n93
  xy_n94_leaf2)

/-- Defining equation for `xy_n94`. -/
lemma xy_n94_def : xy_n94 =
  (.branch (.pos ⟨3, (-1), 0⟩)
  xy_n93
  xy_n94_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n95_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk86, xy_fk88, xy_fk13, xy_fk42
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1189, xy_fk93, xy_fk1190
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1189, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk49
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk1191
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1192
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1193
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1192
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk777, xy_fk1194, xy_fk1195
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1196, xy_fk291, xy_fk1197
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1196, xy_fk291, xy_fk1198
          ],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk1199], xy_eP 0 [xy_fk772], xy_eN (-1),
        xy_eP 0 [xy_fk1189], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk1189], xy_eP 0 [xy_fk1200], xy_eP 0 [xy_fk60],
        xy_eP 0 [xy_fk1201], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk1202], xy_eP 0 [xy_fk1202], xy_eP 0 [xy_fk1189],
        xy_eP 0 [xy_fk1200], xy_eP 0 [xy_fk1203], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk1200], xy_eN (-1), xy_eP 0 [xy_fk55],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk1204], xy_eP 0 [xy_fk1204],
        xy_eP 0 [xy_fk1192], xy_eP 0 [xy_fk1192], xy_eN (-1),
        xy_eP 0 [xy_fk1205], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1205], xy_eN (-1), xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1206],
        xy_eP 0 [xy_fk1206], xy_eP 0 [xy_fk121], xy_eP 0 [xy_fk1009],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk1122], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1207], xy_eN (-1),
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk51],
        xy_eP 0 [xy_fk51], xy_eP 0 [xy_fk51], xy_eP 0 [xy_fk51],
        xy_eP 0 [xy_fk51], xy_eP 0 [xy_fk51], xy_eP 0 [xy_fk51],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1205], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk1207], xy_eN (-1),
        xy_eP 0 [xy_fk1208], xy_eP 0 [xy_fk1081], xy_eP 0 [xy_fk1082],
        xy_eP 0 [xy_fk1082], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1125], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1207],
        xy_eN (-1), xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1209], xy_eP 0 [xy_fk1209],
        xy_eP 0 [xy_fk1209], xy_eP 0 [xy_fk1209], xy_eP 0 [xy_fk1209],
        xy_eP 0 [xy_fk1209], xy_eP 0 [xy_fk1209], xy_eP 0 [xy_fk1209],
        xy_eP 0 [xy_fk1209], xy_eP 0 [xy_fk1209]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n95 : BndCert :=
  (.branch (.pos ⟨(-3), 1, 0⟩)
  xy_n95_leaf1
  xy_n94)

/-- Defining equation for `xy_n95`. -/
lemma xy_n95_def : xy_n95 =
  (.branch (.pos ⟨(-3), 1, 0⟩)
  xy_n95_leaf1
  xy_n94) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n96 : BndCert :=
  (.branch (.pos ⟨1, 1, (-1)⟩)
    xy_n92
    xy_n95)

/-- Defining equation for `xy_n96`. -/
lemma xy_n96_def : xy_n96 =
  (.branch (.pos ⟨1, 1, (-1)⟩)
    xy_n92
    xy_n95) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def certDiff4XY : BndCert :=
  (.branch (.pos ⟨(-1), (-1), 1⟩)
  xy_n65
  xy_n96)

/-- Defining equation for `certDiff4XY`. -/
lemma certDiff4XY_def : certDiff4XY =
  (.branch (.pos ⟨(-1), (-1), 1⟩)
  xy_n65
  xy_n96) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def sumBoundsAccXY (acc : ℤ) : List ActiveEntry → ℤ
  | [] => acc
  | e :: es => sumBoundsAccXY (acc + e.bound) es

private lemma sumBoundsAccXY_eq (acc : ℤ) :
    ∀ es : List ActiveEntry, sumBoundsAccXY acc es = acc + (es.map ActiveEntry.bound).sum
  | [] => by simp [sumBoundsAccXY]
  | e :: es => by
    simp only [sumBoundsAccXY, List.map_cons, List.sum_cons]
    rw [sumBoundsAccXY_eq (acc + e.bound) es]
    ring

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def checkEntriesAccXY (ctx : List LinAtom) : SymPoly → List ActiveEntry → Bool
  | [], [] => true
  | t :: ts, e :: es =>
      if checkTermEntry ctx t e then checkEntriesAccXY ctx ts es else false
  | _, _ => false

private lemma checkEntriesAccXY_eq (ctx : List LinAtom) :
    ∀ (ts : SymPoly) (es : List ActiveEntry), checkEntriesAccXY ctx ts es = checkEntries ctx ts es
  | [], [] => rfl
  | t :: ts, e :: es => by
    simp only [checkEntriesAccXY, checkEntries]
    split <;> rename_i h
    · simp [h, checkEntriesAccXY_eq]
    · simp [h]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

private lemma checkEntries_append (ctx : List LinAtom) :
    ∀ (P₁ P₂ : SymPoly) (e₁ e₂ : List ActiveEntry),
      P₁.length = e₁.length →
      checkEntries ctx (P₁ ++ P₂) (e₁ ++ e₂) =
        (checkEntries ctx P₁ e₁ && checkEntries ctx P₂ e₂)
  | [], P₂, [], e₂, _ => by simp [checkEntries]
  | t :: P₁, P₂, e :: e₁, e₂, hlen => by
    simp only [List.cons_append, checkEntries, Bool.and_assoc]
    rw [checkEntries_append ctx P₁ P₂ e₁ e₂ (Nat.succ.inj hlen)]
  | [], _, _ :: _, _, hlen => by simp at hlen
  | _ :: _, _, [], _, hlen => by simp at hlen

private lemma checkEntries_eq_false (ctx : List LinAtom) :
    ∀ (P : SymPoly) (es : List ActiveEntry), P.length ≠ es.length → checkEntries ctx P es = false
  | [], [], h => (h rfl).elim
  | _ :: P, _ :: es, h => by
    simp only [checkEntries, Bool.and_eq_false_iff]
    right
    exact checkEntries_eq_false ctx P es (fun heq ↦ h (congrArg Nat.succ heq))
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

private lemma checkEntries_split (k : Nat) (ctx : List LinAtom) (P : SymPoly)
    (es : List ActiveEntry) :
    (checkEntries ctx (P.take k) (es.take k) && checkEntries ctx (P.drop k) (es.drop k)) =
      checkEntries ctx P es := by
  by_cases hlen : P.length = es.length
  · have htk : (P.take k).length = (es.take k).length := by simp [hlen]
    conv_rhs => rw [← List.take_append_drop k P, ← List.take_append_drop k es]
    rw [checkEntries_append ctx _ _ _ _ htk]
  · rw [checkEntries_eq_false ctx P es hlen, Bool.and_eq_false_iff]
    have h1 : (P.take k).length ≠ (es.take k).length ∨ (P.drop k).length ≠ (es.drop k).length := by
      simp only [List.length_take, List.length_drop]; omega
    rcases h1 with h | h
    · left; exact checkEntries_eq_false ctx _ _ h
    · right; exact checkEntries_eq_false ctx _ _ h

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def checkEntries40XY (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) : Bool :=
  checkEntriesAccXY ctx (P.take 40) (es.take 40) && checkEntriesAccXY ctx (P.drop 40) (es.drop 40)

private lemma checkEntries40XY_eq (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) :
    checkEntries40XY ctx P es = checkEntries ctx P es := by
  simp only [checkEntries40XY, checkEntriesAccXY_eq, checkEntries_split 40]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def checkEntries80XY (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) : Bool :=
  checkEntries40XY ctx (P.take 80) (es.take 80) && checkEntries40XY ctx (P.drop 80) (es.drop 80)

private lemma checkEntries80XY_eq (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) :
    checkEntries80XY ctx P es = checkEntries ctx P es := by
  simp only [checkEntries80XY, checkEntries40XY_eq, checkEntries_split 80]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def checkEntriesChunkedXY (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) :
    Bool :=
  checkEntries80XY ctx (P.take 160) (es.take 160) && checkEntries80XY ctx (P.drop 160) (es.drop 160)

private lemma checkEntriesChunkedXY_eq (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) :
    checkEntriesChunkedXY ctx P es = checkEntries ctx P es := by
  simp only [checkEntriesChunkedXY, checkEntries80XY_eq, checkEntries_split 160]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def sumBounds40XY (es : List ActiveEntry) : ℤ :=
  sumBoundsAccXY 0 (es.take 40) + sumBoundsAccXY 0 (es.drop 40)

private lemma sumBounds40XY_eq (es : List ActiveEntry) :
    sumBounds40XY es = (es.map ActiveEntry.bound).sum := by
  simp only [sumBounds40XY, sumBoundsAccXY_eq, zero_add]
  conv_rhs => rw [← List.take_append_drop 40 es]
  simp only [List.map_append, List.sum_append]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def sumBounds80XY (es : List ActiveEntry) : ℤ :=
  sumBounds40XY (es.take 80) + sumBounds40XY (es.drop 80)

private lemma sumBounds80XY_eq (es : List ActiveEntry) :
    sumBounds80XY es = (es.map ActiveEntry.bound).sum := by
  simp only [sumBounds80XY, sumBounds40XY_eq]
  conv_rhs => rw [← List.take_append_drop 80 es]
  simp only [List.map_append, List.sum_append]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def sumBoundsChunkedXY (es : List ActiveEntry) : ℤ :=
  sumBounds80XY (es.take 160) + sumBounds80XY (es.drop 160)

private lemma sumBoundsChunkedXY_eq (es : List ActiveEntry) :
    sumBoundsChunkedXY es = (es.map ActiveEntry.bound).sum := by
  simp only [sumBoundsChunkedXY, sumBounds80XY_eq]
  conv_rhs => rw [← List.take_append_drop 160 es]
  simp only [List.map_append, List.sum_append]

/-- Chunked branch-and-bound certificate checker for `certDiff4XY`. -/
@[expose] def bndCertCheckXY (lb : ℤ) (ctx : List LinAtom) : BndCert → Bool
  | .leaf infeas entries =>
      farkasValid ctx infeas ||
        (checkEntriesChunkedXY ctx polyDiff4XYVal entries &&
          decide (lb ≤ sumBoundsChunkedXY entries))
  | .branch atom left right =>
      bndCertCheckXY lb (atom :: ctx) left &&
        bndCertCheckXY lb (atom.negate :: ctx) right

/-- Equivalence of `bndCertCheckXY` with `BndCert.check`. -/
theorem bndCertCheckXY_eq (lb : ℤ) :
    ∀ (cert : BndCert) (ctx : List LinAtom),
      bndCertCheckXY lb ctx cert = cert.check polyDiff4XYVal lb ctx
  | .leaf infeas entries, ctx => by
    simp only [bndCertCheckXY, BndCert.check, checkEntriesChunkedXY_eq, sumBoundsChunkedXY_eq]
  | .branch atom left right, ctx => by
    simp only [bndCertCheckXY, BndCert.check,
      bndCertCheckXY_eq lb left, bndCertCheckXY_eq lb right]

/-- Branch step lemma for `bndCertCheckXY`. -/
lemma bndCertCheckXY_branch {lb : ℤ} {ctx : List LinAtom}
    {atom : LinAtom} {left right : BndCert}
    (hl : bndCertCheckXY lb (atom :: ctx) left = true)
    (hr : bndCertCheckXY lb (atom.negate :: ctx) right = true) :
    bndCertCheckXY lb ctx (.branch atom left right) = true := by
  simp [bndCertCheckXY, hl, hr]

end Papers.arxiv_2410_15329
