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

public import LeanK6.LinkInvariants.Strands.Deform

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

abbrev space (D : Type) : Site D := fun _ => .free

variable {x y : V → E3} {d : V → D} {X Y : I → V → E3}
    {A : Site D} {P Q : Pattern D}

theorem flip (p q : E3) (t : ℝ) : blend q p (1-t) = blend p q t := by unfold blend;module

theorem Proper.next (a : Proper (space D) x y d) (i : V) :
    ∃ j, x j = y i ∧ d j = d i := by
  have b : reaches y x d (y i) (d i) := ⟨i,rfl,0,left_mem_Ico.mpr zero_lt_one,blend_zero _ _⟩
  obtain ⟨j,v,t,m,p⟩ := ((a.site _ : ∀ c, reaches x y d _ c ↔ reaches y x d _ c) _).mpr b
  rcases m.1.eq_or_lt with e|e
  · rw [← e,blend_zero] at p
    exact ⟨j,p,v⟩
  have u := a.back (i:=j) (j:=i)
    (show 1-t ∈ Ico (0:ℝ) 1 from ⟨(sub_pos.mpr m.2).le,by linarith⟩)
    (left_mem_Ico.mpr zero_lt_one) (by rw [flip,p,blend_zero])
  exact ((sub_pos.mpr m.2).ne' u.2).elim

variable [Finite V]

theorem Proper.cycle (a : Proper (space D) x y d) :
    ∃ σ : Equiv.Perm V, y = x ∘ σ ∧ ∀ i, d (σ i) = d i := by
  choose f p q using a.next
  have b : Injective f := fun i j l => a.back.inj ((p i).symm.trans
    ((congrArg x l).trans (p j)))
  exact ⟨Equiv.ofBijective f ⟨b,Finite.surjective_of_injective b⟩,funext fun i => (p i).symm,q⟩

variable [TopologicalSpace I] [PreconnectedSpace I]

theorem common_cycle (b : ∀ i, Continuous fun t => X t i) (c : ∀ i, Continuous fun t => Y t i)
    (p : ∀ t, Proper (space D) (X t) (Y t) d) (a : I) :
    ∃ σ : Equiv.Perm V, (∀ t, Y t = X t ∘ σ) ∧ ∀ i, d (σ i) = d i := by
  choose f h k using fun t => (p t).cycle
  refine ⟨f a,fun t => ?_,k a⟩
  have l (s : I) : ∀ᶠ t in 𝓝 s, f s = f t := by
    have m : ∀ᶠ t in 𝓝 s, ∀ i j, X t j = Y t i → X s j = Y s i := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases e : X s j = Y s i
      · exact Eventually.of_forall fun _ _ => e
      have o : IsOpen {t | X t j ≠ Y t i} := isOpen_ne_fun (b j) (c i)
      filter_upwards [o.eventually_mem e] with t v u
      exact (v u).elim
    filter_upwards [m] with t g
    ext i
    exact (p s).front.inj ((congrFun (h s) i).symm.trans
      (g i _ (congrFun (h t) i).symm).symm)
  have m := isPreconnected_univ.induction₂ (fun i j => f i = f j)
    (fun i _ => (l i).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ e g => e.trans g) (fun _ _ _ _ e => e.symm) (mem_univ t) (mem_univ a)
  rw [h t,m]

omit [Finite V] [TopologicalSpace I] [PreconnectedSpace I] in
theorem Film.closed {F : unitInterval → Pattern D} (h : Film (fun _ => space D) F)
    (S : Stereo) : models S (F 0) = models S (F 1) := by
  obtain ⟨V,i,X,Y,d,b,c,u⟩ := h
  obtain ⟨σ,e,p⟩ := common_cycle b c (fun t => (u t).1) 0
  have a (t) : Clear (X t) (X t ∘ σ) := e t ▸ (u t).1.front
  rw [(u 0).2,(u 1).2,e,e,model_eq (a 0) p,model_eq (a 1) p]
  exact family_ends (travel b a) S _

theorem Deform.closed (h : Deform (space D) P Q) (S : Stereo) : models S P = models S Q := by
  induction h with
  | film p => exact p.closed S
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

end LeanK6.Divisibility.Strands
end

