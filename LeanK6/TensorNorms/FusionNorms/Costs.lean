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

public import LeanK6.TensorNorms.Filtrations.Costs
public import LeanK6.TensorNorms.FusionNorms.Cover

@[expose] public section

/-!
# Norms and contraction bounds on auxiliary words in K
-/


/-!
# Gauges of §6.1 on admissible scalar-lift probes

A label records the finite-dimensional profile of an auxiliary word. Indexing by the
range keeps gauges distinct even when the ambient word spaces have equal dimension.
-/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

namespace Samples

variable {F A D I J : Type} [Field F] {n : ℕ} (e : J ≃ Fin n)

def row (a : Fin n → F) : Matrix Unit J F := Matrix.of fun _ j => a (e j)
def pair (t : Fin n → Matrix D D F) : Matrix (D × D) J F :=
  Matrix.of fun z j => t (e j) z.1 z.2
def joint (a : I → Fin n → F) : Matrix Unit (I × J) F := Matrix.of fun _ z => a z.1 (e z.2)

structure View (F I D : Type) where
  n : ℕ
  goodRow : (Fin n → F) → Prop
  goodPair : (Fin n → Matrix D D F) → Prop
  row : (Fin n → F) → Value
  pair : (Fin n → Matrix D D F) → Value
  joint : (I → Fin n → F) → Value

def family {A : Type*} (f : A → View F I D) : Aux F I D where
  Label := Set.range f
  size i := i.1.n
  goodRow i := i.1.goodRow
  goodPair i := i.1.goodPair
  row i := i.1.row
  pair i := i.1.pair
  joint i := i.1.joint

end Samples

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} t (read b))} [Dominant b hb Λ]
    (M : Forgotten b hb Λ)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    {P X Y U V W Z : Letter.{0} t (read b)}
local notation "K" => Local p
local notation "unit₀" => Letter.empty b hb (read_valid b hb)
local notation "prod₀" => Letter.tensor b hb (read_valid b hb)

def rate (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V K) : Value := by
  classical
  exact if h : f ∈ arrows U.R V.R then M.gauge u v ⟨f,h⟩ else ⊤

theorem rate_of (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V K)
    (h : f ∈ arrows U.R V.R) : M.rate u v f = M.gauge u v ⟨f,h⟩ := by
  simp only [rate,dite_eq_left h]

theorem rate_zero (u : Form b hb Λ U) (v : Form b hb Λ V) : M.rate u v 0 = ⊤ := by
  rw [M.rate_of u v _ (Submodule.zero_mem _)]
  exact (M.norm u v).zero

theorem rate_ne (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V K)
    (h : f ∈ arrows U.R V.R) (ne : f ≠ 0) : M.rate u v f ≠ ⊤ := by
  rw [M.rate_of u v f h]
  exact fun hh => ne (congrArg Subtype.val (((M.norm u v).top _).mp hh))

/-- The three values appearing in the partial trace calculation use
the same auxiliary word and the same enumeration of its basis. -/
def view (x : Form b hb Λ X) (u : Form b hb Λ P)
    (s : Σ Y, Form b hb Λ Y) : Samples.View K X.V P.V :=
  let Y := s.1
  let v := s.2
  let e := Fintype.equivFin Y.V
  { n := Fintype.card Y.V
    goodRow := fun a => Samples.row e a ∈ arrows Y.R (unit₀).R
    goodPair := fun t => Samples.pair e t ∈ arrows Y.R (prod₀ P (State.contra b hb hs P)).R
    row := fun a => M.rate v .unit (Samples.row e a)
    pair := fun t => M.rate v (u.tensor (u.dual hs)) (Samples.pair e t)
    joint := fun a => M.rate (x.tensor v) .unit (Samples.joint e a) }

def aux (x : Form b hb Λ X) (u : Form b hb Λ P) : Aux K X.V P.V :=
  Samples.family (M.view hs x u)

def tag (x : Form b hb Λ X) (u : Form b hb Λ P) (v : Form b hb Λ Y) :
    (M.aux hs x u).Label :=
  ⟨M.view hs x u ⟨Y,v⟩,Set.mem_range_self _⟩

end LeanK6.Power.Half.Double.Fus.Forgotten

end

/-!
# Lower norm bounds on rectangular H-matrices
-/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} t (read b))} [Dominant b hb Λ]
    (M : Forgotten b hb Λ)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    {P X Y U V W Z : Letter.{0} t (read b)}
local notation "K" => Local p
local notation "unit₀" => Letter.empty b hb (read_valid b hb)
local notation "prod₀" => Letter.tensor b hb (read_valid b hb)

def Cost (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V K) (c : Value) : Prop :=
  ∃ h : f ∈ arrows U.R V.R, c ≤ M.gauge u v ⟨f,h⟩

namespace Cost
variable {M : Forgotten b hb Λ}
  {u : Form b hb Λ U} {v : Form b hb Λ V} {z : Form b hb Λ Z} {w : Form b hb Λ W}
  {f : Matrix V.V U.V (Local p)} {g : Matrix W.V V.V (Local p)} {j : Matrix W.V Z.V (Local p)}
  {c d : Value}

theorem bound (h : M.Cost u v f c) : c ≤ M.rate u v f := by
  obtain ⟨hf,h⟩ := h
  rwa [M.rate_of u v f hf]

theorem exact_rate (M : Forgotten b hb Λ) (u : Form b hb Λ U) (v : Form b hb Λ V)
    {f : Matrix V.V U.V K} (h : f ∈ arrows U.R V.R) :
    M.Cost u v f (M.rate u v f) := ⟨h,(M.rate_of u v f h).le⟩

theorem comp (hg : M.Cost v w g d) (hf : M.Cost u v f c) :
    M.Cost u w (g * f) (d+c) := by
  obtain ⟨hi,ha⟩ := hg
  obtain ⟨hj,hb⟩ := hf
  exact ⟨arrows.comp hi hj,(add_le_add ha hb).trans (M.comp u v w ⟨g,hi⟩ ⟨f,hj⟩)⟩

theorem tensor (hf : M.Cost u v f c) (hj : M.Cost z w j d) :
    M.Cost (u.tensor z) (v.tensor w) (f ⊗ₖ j) (c+d) := by
  obtain ⟨hi,ha⟩ := hf
  obtain ⟨hk,ha'⟩ := hj
  exact ⟨arrows.tensor (read_valid b hb) hi hk,
    (add_le_add ha ha').trans_eq (M.tensor u v z w ⟨f,hi⟩ ⟨j,hk⟩).symm⟩

theorem post (hf : M.Cost u v f c) (hg : M.Support v w g) :
    M.Cost u w (g * f) c := by
  have h := (show M.Cost v w g 0 from hg).comp hf
  rwa [zero_add] at h

theorem pre (hg : M.Cost v w g c) (hf : M.Support u v f) :
    M.Cost u w (g * f) c := by
  have h := hg.comp (show M.Cost u v f 0 from hf)
  rwa [add_zero] at h

theorem right (hf : M.Cost u v f c) (hj : M.Support z w j) :
    M.Cost (u.tensor z) (v.tensor w) (f ⊗ₖ j) c := by
  have h := hf.tensor (show M.Cost z w j 0 from hj)
  rwa [add_zero] at h

theorem left (hj : M.Cost z w j d) (hf : M.Support u v f) :
    M.Cost (u.tensor z) (v.tensor w) (f ⊗ₖ j) d := by
  have h := (show M.Cost u v f 0 from hf).tensor hj
  rwa [zero_add] at h

end Cost
end LeanK6.Power.Half.Double.Fus.Forgotten

end

/-! # The only quantitative consequence of §6.2 used by §7. -/
noncomputable section
namespace LeanK6.Power.Half.Double.Fus.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open LeanK6.Flag.TensorSlots
open LeanK6.PartialTrace
open scoped TensorProduct Kronecker
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 5000
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} t (read b))} [Dominant b hb Λ]
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {M : Forgotten b hb Λ} (R : M.Ribbon hs)

local notation "K" => Local p

def Closure (M : Forgotten b hb Λ) : Prop :=
  ∀ {X P : Letter.{0} t (read b)} (x : Form b hb Λ X) (u : Form b hb Λ P)
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : Action t K B) (q : Matrix B P.V K) (j : Matrix P.V B K)
    (L : X.V → Matrix B B K) (A : Matrix P.V (X.V × P.V) K) (r : Value),
    State.good P.R C q → q*j = 1 →
    q * A = State.op L * ((1 : Matrix X.V X.V K) ⊗ₖ q) →
    State.good X.R (Letter.empty b hb (read_valid b hb)).R
      (Matrix.of fun (_ : Unit) i => ptr L i) →
    M.Cost (x.tensor u) u A r →
    M.Cost x .unit (Matrix.of fun (_ : Unit) i => ptr L i) r

end LeanK6.Power.Half.Double.Fus.Stage

end
