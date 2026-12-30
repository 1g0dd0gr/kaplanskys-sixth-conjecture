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

public import LeanK6.LinkInvariants.Strands.Ports

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

variable {x y : V → E3} {z w : W → E3} {d : V → D} {e : W → D} {A B U : Site D}

theorem reaches_sum (x y : V → E3) (z w : W → E3) (d : V → D) (e : W → D) (p : E3) :
    reaches (Sum.elim x z) (Sum.elim y w) (Sum.elim d e) p =
      fun c => reaches x y d p c ∨ reaches z w e p c := by
  funext c
  simp only [reaches,Sum.exists,Sum.elim_inl,Sum.elim_inr]

theorem drawing_sum (x y : V → E3) (z w : W → E3) (d : V → D) (e : W → D) :
    drawing (Sum.elim x z) (Sum.elim y w) (Sum.elim d e) =
      drawing x y d ⊔ drawing z w e := by
  funext c p v
  change (∃ i, _) = (_ ∨ _)
  simp only [Sum.exists,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem clear_sum (a : Clear x y) (b : Clear z w)
    (h : ∀ p c k, reaches x y d p c → reaches z w e p k → False) :
    Clear (Sum.elim x z) (Sum.elim y w) := by
  rintro (i|i) (j|j) s t u v m
  · obtain ⟨rfl,rfl⟩ := a (i:=i) (j:=j) u v m
    exact ⟨rfl,rfl⟩
  · exact (h _ _ _ ⟨i,rfl,_,u,rfl⟩ ⟨j,rfl,_,v,m.symm⟩).elim
  · exact (h _ _ _ ⟨j,rfl,_,v,rfl⟩ ⟨i,rfl,_,u,m⟩).elim
  obtain ⟨rfl,rfl⟩ := b (i:=i) (j:=j) u v m
  exact ⟨rfl,rfl⟩

theorem Proper.merge (f : Proper A x y d) (g : Proper B z w e) (h : Fits A B U) :
    Proper U (Sum.elim x z) (Sum.elim y w) (Sum.elim d e) := by
  have u (p : E3) := (h p).disjoint (f.site p) (g.site p)
  refine ⟨clear_sum f.front g.front fun p c k => (u p c k).1,
    clear_sum f.back g.back fun p c k => (u p c k).2,fun p => ?_⟩
  rw [reaches_sum,reaches_sum]
  exact (h p).combine (f.site p) (g.site p)

theorem Proper.widen (f : Proper A x y d) (h : Fills A B) : Proper B x y d :=
  ⟨f.front,f.back,fun p => (h p).holds_mono (f.site p)⟩

def Draws (A : Site D) (T : Pattern D) : Prop :=
  ∃ (V : Type) (_ : Finite V) (x y : V → E3) (d : V → D), Proper A x y d ∧ T = drawing x y d

def Film [TopologicalSpace I] (U : I → Site D) (P : I → Pattern D) : Prop :=
  ∃ (V : Type) (_ : Finite V) (X Y : I → V → E3) (d : V → D),
    (∀ i, Continuous fun a => X a i) ∧ (∀ i, Continuous fun a => Y a i) ∧
    ∀ a, Proper (U a) (X a) (Y a) d ∧ P a = drawing (X a) (Y a) d

variable [TopologicalSpace I] {U W Z : I → Site D} {P Q : I → Pattern D}

theorem Film.merge (f : Film U P) (g : Film W Q) (h : ∀ i, Fits (U i) (W i) (Z i)) :
    Film Z (fun i => P i ⊔ Q i) := by
  obtain ⟨V,i,x,y,d,b,c,a⟩ := f
  obtain ⟨R,j,z,w,e,u,v,k⟩ := g
  refine ⟨V ⊕ R,inferInstance,fun t => Sum.elim (x t) (z t),fun t => Sum.elim (y t) (w t),
    Sum.elim d e,?_,?_,fun t => ⟨(a t).1.merge (k t).1 (h t),?_⟩⟩
  · exact fun s => by cases s with | inl r => exact b r | inr r => exact u r
  · exact fun s => by cases s with | inl r => exact c r | inr r => exact v r
  simp only [drawing_sum,(a t).2,(k t).2]

theorem Film.widen (f : Film U P) (h : ∀ i, Fills (U i) (W i)) : Film W P := by
  obtain ⟨V,i,x,y,d,b,c,a⟩ := f
  exact ⟨V,i,x,y,d,b,c,fun t => ⟨(a t).1.widen (h t),(a t).2⟩⟩

theorem Film.atTime (f : Film U P) (t : I) : Draws (U t) (P t) := by
  obtain ⟨V,i,x,y,d,b,c,a⟩ := f
  exact ⟨V,i,x t,y t,d,a t⟩

theorem Draws.still {T : Pattern D} (f : Draws A T) :
    Film (fun _ : I => A) (fun _ => T) := by
  obtain ⟨V,i,x,y,d,q⟩ := f
  exact ⟨V,i,fun _ => x,fun _ => y,d,fun _ => continuous_const,fun _ => continuous_const,fun _ => q⟩

end LeanK6.Divisibility.Strands
end

