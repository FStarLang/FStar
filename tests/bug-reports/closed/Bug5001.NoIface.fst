module Bug5001.NoIface

module Self = Bug5001.NoIface

let x = 1
let y = Bug5001.NoIface.x + Self.x + Bug5001.x
