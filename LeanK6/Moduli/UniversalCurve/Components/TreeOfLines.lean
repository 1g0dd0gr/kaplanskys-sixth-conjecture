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

public import LeanK6.Moduli.UniversalCurve.Representability.Labels

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Components
open Data.Field

variable {m : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable (d : Data m K) (f : K →+* R) {i j k a b : Fin m}

open Data.Moving

abbrev Branches (d : Data m K) (R : Type) [CommRing R] := Vtx d × PLine R

def Identify (x y : Branches d R) : Prop :=
  ∃ N : Edge d, x = (N.val,PLine.infinity) ∧
    y = (upper d N,PLine.affine (f (attaching d N)))

abbrev Joined (d : Data m K) (f : K →+* R) := Quot (Identify d f)

def branch (V : Vtx d) (z : PLine R) : Joined d f := Quot.mk _ (V,z)

theorem joined (N : Edge d) :
    branch d f N.val PLine.infinity = branch d f (upper d N) (PLine.affine (f (attaching d N))) :=
  Quot.sound ⟨N,rfl,rfl⟩

def evaluate : Joined d f → Data.Curve (d.push f) :=
  Quot.lift (fun p => component d f p.1 p.2) (by
    rintro x y ⟨N,rfl,rfl⟩
    exact glue d f N)

theorem evaluate_branch (V : Vtx d) (z : PLine R) :
    evaluate d f (branch d f V z) = component d f V z := rfl

theorem evaluate_injective [Nontrivial R] : Function.Injective (evaluate d f) := by
  intro x y
  refine Quot.inductionOn x ?_
  rintro ⟨V,z⟩
  refine Quot.inductionOn y ?_
  rintro ⟨W,w⟩
  change component d f V z = component d f W w → branch d f V z = branch d f W w
  intro h
  by_cases e : V = W
  · subst W
    rw [(component d f V).injective h]
  rcases (intersection d f e).mp h with ⟨N,rfl,rfl,rfl,rfl⟩|⟨N,rfl,rfl,rfl,rfl⟩
  · exact joined d f N
  · exact (joined d f N).symm

def realize (hm : 2 ≤ m) : Joined d (RingHom.id K) ≃ Data.Curve d :=
  Equiv.ofBijective (evaluate d (RingHom.id K)) ⟨evaluate_injective d _,by
    intro p
    obtain ⟨V,z,h⟩ := cover d hm p
    exact ⟨branch d (RingHom.id K) V z,h.symm⟩⟩

def mark (hm : 2 ≤ m) (k : Option (Fin m)) : Joined d f :=
  branch d f ((Data.Field.reconstruct d).platform hm k) (labelPosition d f hm k)

theorem realize_mark (hm : 2 ≤ m) (k : Option (Fin m)) :
    realize d hm (mark d (RingHom.id K) hm k) = point (marked d k) :=
  (on_platform d (RingHom.id K) hm k).symm

def change (g : R →+* S) : Joined d f → Joined d (g.comp f) :=
  Quot.lift (fun p => branch d (g.comp f) p.1 (PLine.map g p.2)) (by
    rintro x y ⟨N,rfl,rfl⟩
    simp only [PLine.map_infinity,PLine.map_affine]
    exact joined d (g.comp f) N)

theorem change_apply (g : R →+* S) (p : Joined d f) :
    baseChange (d.push f) g (evaluate d f p) = evaluate d (g.comp f) (change d f g p) := by
  refine Quot.inductionOn p ?_
  rintro ⟨V,z⟩
  exact component_map d f V g z

open Universal

variable [IsAlgClosed K] [Algebra ℂ K]

def fiberOfLines (hm : 2 ≤ m) :
    Joined d (RingHom.id K) ≃ Fiber (global (S:=spec K) d) :=
  (realize d hm).trans (geometricFiber d)

def forgetFiber (hm : 2 ≤ m) :
    Joined d (RingHom.id K) ≃ {y : CrossRatios (m+1) (spec K) // forget y = global (S:=spec K) d} :=
  (realize d hm).trans (geometricForget d)

theorem mark_fiber (hm : 2 ≤ m) (k : Option (Fin m)) :
    fiberOfLines d hm (mark d (RingHom.id K) hm k) = Universal.point (global (S:=spec K) d) k := by
  rw [fiberOfLines,Equiv.trans_apply,realize_mark,geometric_mark]

theorem any_fiber (hm : 2 ≤ m) (x : CrossRatios m (spec K)) :
    ∃ q : Data m K, global (S:=spec K) q = x ∧
      ∃ e : Joined q (RingHom.id K) ≃ Fiber x, ∀ k,
        e (mark q (RingHom.id K) hm k) = Universal.point x k := by
  obtain ⟨q,rfl⟩ := trivialize x
  exact ⟨q,rfl,fiberOfLines q hm,mark_fiber q hm⟩

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
