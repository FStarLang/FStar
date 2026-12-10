module IOUtf8

/// [FStar.IO.read_line] on input that is not well-formed UTF-8: F* strings
/// are UTF-8, so each ill-formed sequence comes back as U+FFFD rather than as
/// the raw bytes.  The fixture holds a valid line, a stray 0xff and a
/// truncated three-byte sequence; each line is printed as the hex of its
/// UTF-8 encoding so the replacement is visible.

open FStar.All
open FStar.IO

let rec dump (fd : fd_read) : ML unit =
  match (try Some (read_line fd) with | EOF -> None | e -> raise e) with
  | Some l ->
    print_string (FStar.Bytes.hex_of_string l ^ "\n");
    dump fd
  | None -> close_read_file fd

let main () : ML unit = dump (open_read_file "IOUtf8.txt")
