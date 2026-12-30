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
public import LeanK6.SphereIntegrality.ComplexAnalysis.DirectionChoice

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {x : E} {a b : E → ℂ} {P : E → Prop}

theorem Decided.comp {Y : Type} {T : E → Y} {f : F → E} {z : F}
    (d : Decided T x) (k : Hol f z) (e : f z = x) : Decided (T ∘ f) z := by
  obtain ⟨s,a,U,u,p⟩ := d
  have t := k.cont.tendsto
  rw [e] at t
  refine ⟨s.image (· ∘ f),?_,_,t u,fun y m w n r => p _ m _ n
    (fun g h => r (g ∘ f) (Finset.mem_image_of_mem _ h))⟩
  intro b c
  obtain ⟨g,l,rfl⟩ := Finset.mem_image.mp c
  exact (a g l).comp_of_eq k e

theorem Decided.choice {ι : Type} [Finite ι] {R : ι → ℂ → Prop} (h : ∀ i, Decided (R i) 0)
    (k : ∃ᶠ y in 𝓝[≠] (0:ℂ), ∃ i, R i y) : ∃ i, ∀ᶠ y in 𝓝[≠] (0:ℂ), R i y := by
  obtain ⟨i,t⟩ := frequently_exists.mp k
  obtain ⟨a,p⟩ := (h i).punctured
  obtain ⟨y,m,l⟩ := (t.and_eventually p).exists
  exact ⟨i,p.mono fun _ e => e.symm ▸ (l ▸ m : a)⟩

def Arc (P : E → Prop) (x : E) : Prop :=
  ∃ v : ℂ → E, Hol v 0 ∧ v 0 = x ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), v z ≠ x ∧ P (v z)

theorem Arc.mono {Q : E → Prop} (k : Arc P x) (a : ∀ᶠ y in 𝓝 x, P y → Q y) : Arc Q x := by
  obtain ⟨v,c,rfl,m⟩ := k
  refine ⟨v,c,rfl,?_⟩
  filter_upwards [m,(c.cont.tendsto.mono_left nhdsWithin_le_nhds).eventually a] with z u w
  exact ⟨u.1,w u.2⟩

theorem Arc.push {Q : F → Prop} {p : E → F} {y : F}
    (k : Arc (Q ∘ p) x) (a : Hol p x) (u : p x = y) (e : Function.Injective p) : Arc Q y := by
  obtain ⟨v,c,rfl,m⟩ := k
  exact ⟨p ∘ v,a.comp c,u,m.mono fun _ t => ⟨fun b => t.1 (e (b.trans u.symm)),t.2⟩⟩

variable {f : E × ℂ → ℂ} {Q : E × ℂ → Prop} {R : ℝ}

theorem Tube.pull {v : F → E} {y : F} (h : Tube f x 0 R) (k : Hol v y) (u : v y = x) :
    Tube (fun p : F × ℂ => f (v p.1,p.2)) y 0 R := by
  subst x
  exact ⟨h.pos,fun z m => (h.inside z m).comp_of_eq
    ((k.comp (f := Prod.fst) (x := (y,z)) Hol.fst).prod Hol.snd) rfl,h.boundary⟩

theorem Tube.lift (h : Tube f 0 0 R) (u : ∀ w ∈ closedBall (0:ℂ) R, f (0,w) = 0 → w = 0)
    (d : Decided Q 0) (k : Arc (fun y => ∃ z ∈ closedBall (0:ℂ) R, f (y,z) = 0 ∧ Q (y,z)) 0) :
    Arc Q 0 := by
  obtain ⟨a,b,c,l⟩ := k
  let g := fun p : ℂ × ℂ => f (a p.1,p.2)
  have t : Tube g 0 0 R := h.pull b c
  obtain ⟨e,I,ft,v,w,z⟩ := t.power (fun y m => by simp only [g,c]; exact u y m)
  let ψ := fun (i : I) (s : ℂ) => (a (s^e),v i s)
  have q (i) : Hol (ψ i) 0 :=
    (b.comp_of_eq ((Hol.id _).pow e) (zero_pow w.pos.ne')).prod (w.hol i)
  have m (i) : ψ i 0 = 0 := by simp [ψ,zero_pow w.pos.ne',c,z,Prod.mk_zero_zero]
  have p : ∀ᶠ s in 𝓝[≠] (0:ℂ), ∃ i, Q (ψ i s) := by
    filter_upwards [(power_puncture w.pos).eventually l,w.labels,
      (power_puncture w.pos).eventually (t.near.filter_mono nhdsWithin_le_nhds)] with s j y t'
    obtain ⟨r,r₁,r₂,r₃⟩ := j.2
    obtain ⟨i,rfl⟩ := (y.2 r).mp (t'.disc.mem.mpr ⟨r₁,r₂⟩)
    exact ⟨i,r₃⟩
  obtain ⟨i,o⟩ := Decided.choice (R := fun i => Q ∘ ψ i) (fun i => d.comp (q i) (m i)) p.frequently
  refine ⟨ψ i,q i,m i,?_⟩
  filter_upwards [o,(power_puncture w.pos).eventually l] with s k j using
    ⟨fun e => j.1 (congrArg Prod.fst e),k⟩

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
