From Stdlib Require Import List Strings.Byte.
Import ListNotations.

(* Milestone 1: finite trace contract for stdin-only byte copy through the
   root byte I/O interface, one byte per call. *)
Inductive read_event :=
| NextByte (value : byte)
| EndOfInput
| ReadError.

Inductive copy_outcome :=
| Copied (stdout : list byte)
| Failed (stdout : list byte).

Definition prepend (value : byte) (outcome : copy_outcome) : copy_outcome :=
  match outcome with
  | Copied stdout => Copied (value :: stdout)
  | Failed stdout => Failed (value :: stdout)
  end.

(* A successful write emits its byte. A failed one emits no byte at this
   abstract boundary. An incomplete trace has no specified final outcome. *)
Fixpoint copy_spec (reads : list read_event) (writes : list bool)
  : option copy_outcome :=
  match reads with
  | [] => None
  | EndOfInput :: _ => Some (Copied [])
  | ReadError :: _ => Some (Failed [])
  | NextByte value :: rest =>
      match writes with
      | [] => None
      | false :: _ => Some (Failed [])
      | true :: remaining => option_map (prepend value) (copy_spec rest remaining)
      end
  end.

Definition implements_copy
    (runs : list read_event -> list bool -> copy_outcome -> Prop) : Prop :=
  forall reads writes outcome,
    (exists specified, copy_spec reads writes = Some specified) ->
    (runs reads writes outcome <-> copy_spec reads writes = Some outcome).

Example preserves_nul :
  copy_spec [NextByte Byte.x00; NextByte Byte.x61; EndOfInput] [true; true]
  = Some (Copied [Byte.x00; Byte.x61]).
Proof. reflexivity. Qed.

Example preserves_prefix_on_write_error :
  copy_spec [NextByte Byte.x61; NextByte Byte.x62; EndOfInput] [true; false]
  = Some (Failed [Byte.x61]).
Proof. reflexivity. Qed.

Example preserves_prefix_on_read_error :
  copy_spec [NextByte Byte.x61; ReadError] [true] = Some (Failed [Byte.x61]).
Proof. reflexivity. Qed.

(* Full profile: success for finite input with conforming, progressing streams. *)
Definition implements_identity (run : list byte -> list byte -> Prop) : Prop :=
  forall input output, run input output <-> output = input.
