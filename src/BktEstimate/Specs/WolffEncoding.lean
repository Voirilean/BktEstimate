import BktEstimate.Specs.WolffGeometry

/-! Coordinate model for Lemma 8.4 on pp. 26–27. A frame sends coordinates
to original points, so test lines can be used directly with TripleBound.
The extra parameter w allows bristles of constant height. -/

namespace Specs.WolffEncoding

open Specs.MainStatement Specs.WolffGeometry
open Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def ray (f : F → F → F → Point F) (x y z u v w : F) : Line F :=
  Finset.univ.image fun r : F => f (x + u * r) (y + v * r) (z + w * r)

structure Frame (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  pt : F → F → F → Point F
  inj : ∀ {x y z x' y' z' : F}, pt x y z = pt x' y' z' →
    x = x' ∧ y = y' ∧ z = z'
  straight : ∀ x y z u v w : F, u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 →
    IsLine3 (ray pt x y z u v w)

def baseA (e : Frame F) : Line F := ray e.pt 0 0 0 1 0 0
def baseB (e : Frame F) : Line F := ray e.pt 0 0 1 0 1 0
def pivot (e : Frame F) : Line F := ray e.pt 0 0 0 0 0 1

structure Stem (F : Type) [Field F] where
  x : F
  y : F
  hx : x ≠ 0
  hy : y ≠ 0

structure Bristle (F : Type) [Field F] where
  u : F
  v : F
  z : F
  w : F
  hu : u ≠ 0
  hv : v ≠ 0
  hz : z ≠ 0
  hz1 : z ≠ 1

def stemLine (e : Frame F) (p : Stem F) : Line F :=
  ray e.pt p.x 0 0 (-p.x) p.y 1

def bristleLine (e : Frame F) (d : Bristle F) : Line F :=
  ray e.pt 0 0 d.z d.u d.v d.w

def coords (a b c : F) : Fin 3 → F :=
  fun i => if i = 0 then a else if i = 1 then b else c

def pointCode (p : Stem F) : ProjPoint F :=
  Quotient.mk (dilationSetoid F) ⟨coords p.x⁻¹ p.y⁻¹ 1, by
    intro he
    have h := congrFun he 2
    simp [coords] at h⟩

def lineCode (d : Bristle F) : ProjLine F :=
  Quotient.mk (dilationSetoid F) ⟨coords (d.u * d.z) (d.v * (d.z - 1)) d.w, by
    intro he
    have h := congrFun he 0
    exact (mul_ne_zero d.hu d.hz) (by simpa [coords] using h)⟩

/-- Two disjoint test lines, both missing the pivot. All bristles in a
single fiber meet both. The third test line is the pivot itself. -/
def FiberPair (e : Frame F) (d : Bristle F) : Prop :=
  ∃ b c : Line F, IsLine3 b ∧ IsLine3 c ∧ Disjoint b c ∧
    Disjoint b (pivot e) ∧ Disjoint c (pivot e) ∧
    ∀ d' : Bristle F, lineCode d' = lineCode d → Joins b c (bristleLine e d')

end Specs.WolffEncoding
