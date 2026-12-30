/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Moduli.RootStacks.Equations.Cocycle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

variable {U V : Tree m}

namespace Coarse

structure Common (q : Coarse T R) (p : Coarse U R) : Prop where
  meets : q.Meets U
  eq : p = q.move U meets

namespace Common

variable {q : Coarse T R} {p : Coarse U R} {x : Coarse V R}

theorem refl (q : Coarse T R) : q.Common q := ⟨q.meets_self,q.move_self.symm⟩

theorem symm (h : q.Common p) : p.Common q := by
  obtain ⟨o,rfl⟩ := h
  exact ⟨meets_symm o,(move_back o).symm⟩

theorem trans (h : q.Common p) (g : p.Common x) : q.Common x := by
  obtain ⟨o,rfl⟩ := h
  obtain ⟨u,rfl⟩ := g
  exact ⟨meets_trans o u,move_move o (meets_trans o u)⟩

theorem push (h : q.Common p) (f : R →+* S) : (q.push f).Common (p.push f) := by
  obtain ⟨o,rfl⟩ := h
  exact ⟨meets_map f o,move_map f q o⟩

def weight (h : q.Common p) (hm : 2 ≤ m) (k : Index m) : Rˣ := q.link hm h.meets k

theorem weight_refl (q : Coarse T R) (hm : 2 ≤ m) (k : Index m) :
    (refl q).weight hm k = 1 := q.link_one hm k

theorem weight_symm (h : q.Common p) (hm : 2 ≤ m) (k : Index m) :
    h.symm.weight hm k = (h.weight hm k)⁻¹ := by
  obtain ⟨o,rfl⟩ := h
  exact q.link_inv hm o k

theorem weight_trans (h : q.Common p) (g : p.Common x) (hm : 2 ≤ m) (k : Index m) :
    h.weight hm k * g.weight hm k = (h.trans g).weight hm k := by
  obtain ⟨o,rfl⟩ := h
  exact q.link_trans hm o (meets_trans o g.meets) k

theorem weight_push (h : q.Common p) (f : R →+* S) (hm : 2 ≤ m) (k : Index m) :
    Units.map f.toMonoidHom (h.weight hm k) = (h.push f).weight hm k :=
  q.link_map hm f _ k

theorem weight_section (h : q.Common p) (hm : 2 ≤ m) (k : Index m) :
    (h.weight hm k : R) * p.sectionAt k = q.sectionAt k := by
  obtain ⟨o,rfl⟩ := h
  exact q.link_section hm o k

theorem complex {q : Coarse T ℂ} {p : Coarse U ℂ} :
    q.Common p ↔ p.curve = q.curve := by
  constructor
  · rintro ⟨o,rfl⟩
    exact q.move_complex o
  · intro e
    have o : q.Meets U := overlap_complex.mpr (e ▸ p.curve_mem)
    exact ⟨o,curve_injective (e.trans (q.move_complex o).symm)⟩

theorem weight_complex {q : Coarse T ℂ} {p : Coarse U ℂ} (h : q.Common p)
    (hm : 2 ≤ m) (k : Index m) :
    (h.weight hm k : ℂ) = changeAt hm U T q.curve k :=
  q.link_complex hm h.meets k

end Common

end Coarse

end LeanK6.Divisibility.RootAlgebra
end
